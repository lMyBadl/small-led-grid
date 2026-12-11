"""
sync-parts.py - keep the project library in step with parts.txt

Add or remove an LCSC number in parts.txt, then run:

    python scripts/sync-parts.py

and the script will:
  1. import new parts (symbol + footprint + 3D model) with easyeda2kicad
  2. look each part up on LCSC and fill in Value, Description, Datasheet, Manufacturer,
     MPN, Package, the reference prefix (R, C, D, U, ...) and spec fields
     (Tolerance, Power, Voltage, Vf, If, Color, ...)
  3. tidy symbols: passive pin types, hidden pin names/numbers on two-terminal parts,
     hidden fields stacked neatly under the symbol
  4. remove parts that are no longer in parts.txt (symbols, unused footprints and
     3D models are moved to libraries/.removed/, not deleted)
  5. strip silkscreen outlines from resistor/capacitor footprints
  6. keep every path portable (${KIPRJMOD}/libraries/...)

Other options:
    python scripts/sync-parts.py --cart export_cart_XXXX.csv   # replace parts.txt from an LCSC cart export
    python scripts/sync-parts.py --dry-run                     # show what would change, touch nothing
    python scripts/sync-parts.py --no-prune                    # don't remove anything
    python scripts/sync-parts.py --refresh                     # re-download LCSC data (normally cached)

Close the Symbol and Footprint editors before running. Afterwards, in KiCad:
  Schematic Editor -> Tools -> Update Symbols from Library
  PCB Editor       -> Tools -> Update PCB from Schematic, then Update Footprints from Library

Layout:
  small-led-grid/
    parts.txt
    libraries/small-led-lcsc.kicad_sym, small-led-lcsc.pretty/, small-led-lcsc.3dshapes/
    scripts/sync-parts.py
"""
import argparse
import csv
import datetime as dt
import json
import re
import shutil
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

# --------------------------------------------------------------------------- config
PROJECT = Path(__file__).resolve().parent.parent
LIB_NAME = "small-led-lcsc"
LIB_DIR = PROJECT / "libraries"
SYM = LIB_DIR / f"{LIB_NAME}.kicad_sym"
PRETTY = LIB_DIR / f"{LIB_NAME}.pretty"
SHAPES = LIB_DIR / f"{LIB_NAME}.3dshapes"
PARTS_FILE = PROJECT / "parts.txt"
CACHE = LIB_DIR / ".lcsc-cache"
REMOVED = LIB_DIR / ".removed"
SILK_BACKUP = LIB_DIR / ".backup" / "silk"
MODEL_PREFIX = "${KIPRJMOD}/libraries/" + f"{LIB_NAME}.3dshapes/"

IMPORT_DELAY = 5        # seconds between easyeda2kicad downloads (avoids HTTP 403)
CACHE_DAYS = 30

# Hand-made symbols whose name doesn't match the LCSC MPN: symbol name -> LCSC number.
# (Or just give the symbol an "LCSC Part" field with the number.)
NAME_ALIASES = {
    "GM1640": "C55597099",
}

# Per-part tweaks applied on top of the LCSC data: {LCSC: {field: value}}.
OVERRIDES = {
    "C7420563": {"Vf": "R 2.2V, G/B 3.2V"},   # LCSC lists "2.2V;3.2V"
    "C7420557": {"Vf": "R 2.4V, G/B 3.3V"},   # LCSC lists "2.4V;3.3V"
}

# LCSC parameter name -> KiCad field name.
PARAM_NAMES = {
    "Power(Watts)": "Power",
    "Voltage Rating": "Voltage",
    "Voltage - Forward(Vf)": "Vf",
    "Forward Current": "If",
    "Illumination Color": "Color",
    "Tolerance": "Tolerance",
    "Wavelength": "Wavelength",
    "Luminous Intensity": "Intensity",
    "Viewing Angle": "Viewing Angle",
}
SKIP_PARAMS = {"Resistance", "Capacitance", "Type", "Operating Temperature",
               "Lamp Holder Type", "Color Temperature", "Peak Wavelength", "Half wave width"}

# Fields this script owns (so stale ones can be removed when data changes).
# Includes names used by the older update-part-fields.py.
LEGACY_FIELDS = {"Vf", "If", "Color", "Wavelength", "Tolerance", "Power", "Voltage",
                 "Dielectric", "Package", "Supply", "Rating", "Manufacturer", "MPN",
                 "Intensity", "Viewing Angle", "Tempco"}
KEEP_PLACE = {"Reference", "Value", "Footprint", "Datasheet"}
ANCHOR = {"Reference", "Value", "Footprint"}   # stacked fields go below these

# --------------------------------------------------------------------------- s-expr helpers
PROP_RE = re.compile(r'\(property\s+"((?:[^"\\]|\\.)*)"\s+"((?:[^"\\]|\\.)*)"')
AT_RE = re.compile(r"\(at\s+(-?[\d.]+)\s+(-?[\d.]+)(?:\s+(-?[\d.]+))?\s*\)")
PIN_RE = re.compile(r"\(pin\s+(\w+)\s+\w+\s*\(at\s+-?[\d.]+\s+(-?[\d.]+)")


def esc(s):
    return s.replace("\\", "\\\\").replace('"', '\\"')


def block_end(text, start):
    depth, i, in_str = 0, start, False
    while i < len(text):
        c = text[i]
        if in_str:
            if c == "\\":
                i += 1
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise ValueError("Unbalanced parentheses")


def children(text, root):
    """Yield (start, end) of each direct child list of the list starting at text[root]."""
    root_end = block_end(text, root)
    i = root + 1
    while i < root_end - 1:
        c = text[i]
        if c == '"':
            i += 1
            while text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            continue
        if c == "(":
            e = block_end(text, i)
            yield i, e
            i = e
            continue
        i += 1


def strip_with_line(text, s, e):
    """Remove text[s:e] plus its leading indentation/newline."""
    ls = s
    while ls > 0 and text[ls - 1] in " \t":
        ls -= 1
    if ls > 0 and text[ls - 1] == "\n":
        ls -= 1
    return text[:ls] + text[e:]


def get_props(block):
    return {m.group(1): m.group(2) for m in PROP_RE.finditer(block)}


def prop_span(block, name):
    for m in PROP_RE.finditer(block):
        if m.group(1) == name:
            return m, block_end(block, m.start())
    return None, None


def set_field(block, name, value):
    m, _ = prop_span(block, name)
    if m:
        return block[:m.start(2)] + esc(value) + block[m.end(2):]
    props = list(PROP_RE.finditer(block))
    at = block_end(block, props[-1].start()) if props else block.index("\n")
    new = (f'\n    (property "{esc(name)}" "{esc(value)}" (at 0 0 0)'
           f' (effects (font (size 1.27 1.27)) hide))')
    return block[:at] + new + block[at:]


def remove_field(block, name):
    m, e = prop_span(block, name)
    return strip_with_line(block, m.start(), e) if m else block


def stack_fields(block, names):
    ys = []
    for m in PROP_RE.finditer(block):
        if m.group(1) in ANCHOR:
            a = AT_RE.search(block, m.start(), block_end(block, m.start()))
            if a:
                ys.append(float(a.group(2)))
    ys += [float(p.group(2)) for p in PIN_RE.finditer(block)]
    y = (min(ys) if ys else 0) - 2.54
    for name in names:
        m, e = prop_span(block, name)
        if not m:
            continue
        a = AT_RE.search(block, m.start(), e)
        if a:
            block = block[:a.start()] + f"(at 0 {y:.2f} 0)" + block[a.end():]
            y -= 2.54
    return block


def hide_pin_text(block, new_format):
    for head in ("pin_names", "pin_numbers"):
        m = re.search(r"\(" + head + r"\b", block)
        if m:
            block = strip_with_line(block, m.start(), block_end(block, m.start()))
    hide = "(hide yes)" if new_format else "hide"
    ins = f"\n    (pin_numbers {hide})\n    (pin_names (offset 0) {hide})"
    at = re.match(r'\(symbol\s+"(?:[^"\\]|\\.)*"', block).end()
    return block[:at] + ins + block[at:]


def symbols(text):
    """[(start, end, name)] for every top-level symbol in the library text."""
    root = text.index("(kicad_symbol_lib")
    out = []
    for s, e in children(text, root):
        m = re.match(r'\(symbol\s+"((?:[^"\\]|\\.)*)"', text[s:e])
        if m:
            out.append((s, e, m.group(1)))
    return out


def norm(s):
    return re.sub(r"[^A-Z0-9]", "", s.upper())


# --------------------------------------------------------------------------- parts list
def read_parts():
    if not PARTS_FILE.exists():
        sys.exit(f"Can't find {PARTS_FILE}. Create it (one LCSC number per line) "
                 f"or run with --cart <export.csv>.")
    ids = []
    for line in PARTS_FILE.read_text(encoding="utf-8").splitlines():
        m = re.match(r"\s*(C\d+)\b", line, re.I)
        if m and m.group(1).upper() not in ids:
            ids.append(m.group(1).upper())
    return ids


def parts_from_cart(path):
    with open(path, newline="", encoding="utf-8-sig") as f:
        rows = list(csv.DictReader(f))
    lines = ["# LCSC part numbers for this project - one per line, anything after # is a comment.",
             "# Add or delete a line, then run:  python scripts/sync-parts.py", ""]
    for r in rows:
        pid = (r.get("LCSC#") or r.get("LCSC Part Number") or "").strip()
        if re.fullmatch(r"C\d+", pid):
            lines.append(f"{pid:<11}# {r.get('MPN', '').strip()}  {r.get('Description', '').strip()[:60]}")
    PARTS_FILE.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {len(lines) - 3} parts to {PARTS_FILE.name}")


# --------------------------------------------------------------------------- LCSC data
def lcsc_info(pid, refresh=False):
    CACHE.mkdir(parents=True, exist_ok=True)
    cf = CACHE / f"{pid}.json"
    if cf.exists() and not refresh:
        age = time.time() - cf.stat().st_mtime
        if age < CACHE_DAYS * 86400:
            return json.loads(cf.read_text(encoding="utf-8"))
    url = f"https://wmsc.lcsc.com/ftps/wm/product/detail?productCode={pid}"
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)", "Accept": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            data = json.loads(r.read().decode("utf-8"))
        result = data.get("result")
        if not result:
            raise ValueError("no result")
        cf.write_text(json.dumps(result, ensure_ascii=False), encoding="utf-8")
        time.sleep(0.5)
        return result
    except Exception as ex:
        if cf.exists():
            print(f"  ! LCSC lookup failed for {pid} ({ex}); using cached data")
            return json.loads(cf.read_text(encoding="utf-8"))
        print(f"  ! LCSC lookup failed for {pid} ({ex})")
        return None


def categories(info):
    names = [c.get("catalogNameEn", "") for c in info.get("parentCatalogList") or []]
    names += [info.get("parentCatalogName") or "", info.get("catalogName") or ""]
    return " | ".join(names)


REF_RULES = [   # first match wins; matched against LCSC category names (whole words)
    (r"drivers?|controllers?|regulators?|converters?|amplifiers?|sensors?", "U"),
    (r"resistors?", "R"), (r"capacitors?", "C"), (r"inductors?", "L"), (r"ferrite", "FB"),
    (r"leds?|diodes?|esd|tvs", "D"),
    (r"transistors?|mosfets?|bjts?", "Q"),
    (r"switch(es)?|buttons?", "SW"),
    (r"connectors?|headers?|receptacles?", "J"),
    (r"crystals?|oscillators?|resonators?", "Y"),
    (r"fuses?", "F"), (r"buzzers?", "BZ"),
]


def is_led(info):
    return re.search(r"\bleds?\b", categories(info), re.I) is not None


def ref_prefix(info):
    c = categories(info)
    for pat, ref in REF_RULES:
        if re.search(r"\b(" + pat + r")\b", c, re.I):
            return ref
    return "U"


def fmt_resistance(v):
    v = v.replace(" ", "")
    m = re.fullmatch(r"([\d.]+)\s*([mkMG]?)Ω", v)
    if not m:
        return v
    num, mult = m.groups()
    return num + (mult if mult else "R")


def build_fields(pid, info):
    params = {p["paramNameEn"]: p["paramValueEn"] for p in info.get("paramVOList") or []
              if p.get("paramValueEn") not in (None, "", "-")}
    main = [p["paramNameEn"] for p in info.get("paramVOList") or []
            if p.get("isMain") and p.get("paramValueEn") not in (None, "", "-")]
    ref = ref_prefix(info)
    cats = categories(info).lower()
    mpn = info.get("productModel") or pid

    if ref == "R" and "Resistance" in params:
        value = fmt_resistance(params["Resistance"])
    elif ref == "C" and "Capacitance" in params:
        value = params["Capacitance"]
    elif is_led(info) and "addressable" not in cats and "Illumination Color" in params:
        col = params["Illumination Color"]
        value = "RGB" if "," in col else col
    else:
        value = mpn

    desc = (info.get("productIntroEn") or info.get("productNameEn") or "").strip()
    desc = re.sub(r"\s*RoHS$", "", desc).strip()

    f = {"Reference": ref, "Value": value, "Description": desc,
         "Manufacturer": info.get("brandNameEn") or "", "MPN": mpn,
         "Package": info.get("encapStandard") or ""}
    if info.get("pdfUrl"):
        f["Datasheet"] = info["pdfUrl"]
    for name in main:
        if name in SKIP_PARAMS:
            continue
        if name == "Temperature Coefficient":
            key = "Dielectric" if ref == "C" else "Tempco"
        else:
            key = PARAM_NAMES.get(name) or re.sub(r"\s*\(.*?\)", "", name).strip()
        f[key] = params[name]
    f.update(OVERRIDES.get(pid, {}))
    return {k: v for k, v in f.items() if v}


# --------------------------------------------------------------------------- layout migration
def migrate_layout(dry):
    LIB_DIR.mkdir(exist_ok=True)
    for item in (f"{LIB_NAME}.kicad_sym", f"{LIB_NAME}.pretty", f"{LIB_NAME}.3dshapes"):
        old, new = PROJECT / item, LIB_DIR / item
        if old.exists() and not new.exists():
            print(f"  moving {item} -> libraries/")
            if not dry:
                shutil.move(str(old), str(new))
        elif old.exists() and new.exists():
            print(f"  ! both {item} and libraries/{item} exist - using libraries/, "
                  f"please delete the one in the project root")

    for table, target in (("sym-lib-table", f"${{KIPRJMOD}}/libraries/{LIB_NAME}.kicad_sym"),
                          ("fp-lib-table", f"${{KIPRJMOD}}/libraries/{LIB_NAME}.pretty")):
        t = PROJECT / table
        if not t.exists():
            print(f"  ! {table} not found - add '{LIB_NAME}' as a project library in KiCad "
                  f"with path {target}")
            continue
        text = t.read_text(encoding="utf-8")
        pat = re.compile(r'(\(lib\s+\(name\s+"?' + re.escape(LIB_NAME) + r'"?\).*?\(uri\s+")([^"]*)(")', re.S)
        m = pat.search(text)
        if not m:
            print(f"  ! '{LIB_NAME}' isn't in {table} - add it in KiCad with path {target}")
        elif m.group(2) != target:
            print(f"  {table}: {m.group(2)} -> {target}")
            if not dry:
                t.write_text(text[:m.start(2)] + target + text[m.end(2):], encoding="utf-8")


def fix_model_paths(dry):
    pat = re.compile(r'(\(model\s+"?)[^"\n]*?' + re.escape(LIB_NAME) + r"\.3dshapes[/\\]")
    for f in PRETTY.glob("*.kicad_mod"):
        t = f.read_text(encoding="utf-8")
        n = pat.sub(lambda m: m.group(1) + MODEL_PREFIX, t)
        if n != t and not dry:
            f.write_text(n, encoding="utf-8", newline="\n")


# --------------------------------------------------------------------------- import
def ensure_easyeda2kicad():
    try:
        import easyeda2kicad  # noqa: F401
        return True
    except ImportError:
        print("Installing easyeda2kicad...")
        r = subprocess.run([sys.executable, "-m", "pip", "install", "--quiet", "easyeda2kicad"])
        if r.returncode:
            print("  ! couldn't install easyeda2kicad - run:  python -m pip install easyeda2kicad")
        return r.returncode == 0


def import_part(pid):
    """Returns 'ok', 'fail' or 'ratelimit'."""
    r = subprocess.run([sys.executable, "-m", "easyeda2kicad", "--full", f"--lcsc_id={pid}",
                        "--output", str(LIB_DIR / LIB_NAME), "--overwrite"],
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    out = (r.stdout or "") + (r.stderr or "")
    for line in out.splitlines():
        if line.strip() and not line.startswith("--"):
            print("    " + line.strip())
    if "403" in out:
        return "ratelimit"
    if r.returncode != 0 or "[ERROR]" in out:
        return "fail"
    return "ok"


# --------------------------------------------------------------------------- silkscreen
SILK_RE = re.compile(r'\(layer\s+"?[FB]\.Silk(?:S|screen)"?\s*\)')
GRAPHICS = ("fp_line", "fp_arc", "fp_circle", "fp_poly", "fp_rect", "fp_curve")


def clean_silk(fp_path, dry):
    t = fp_path.read_text(encoding="utf-8")
    root = t.index("(")
    kill = [(s, e) for s, e in children(t, root)
            if re.match(r"\(\s*(" + "|".join(GRAPHICS) + r")\b", t[s:s + 20]) and SILK_RE.search(t[s:e])]
    if not kill or dry:
        return len(kill)
    SILK_BACKUP.mkdir(parents=True, exist_ok=True)
    bk = SILK_BACKUP / fp_path.name
    if not bk.exists():
        shutil.copy2(fp_path, bk)
    for s, e in reversed(kill):
        t = strip_with_line(t, s, e)
    fp_path.write_text(t, encoding="utf-8", newline="\n")
    return len(kill)


# --------------------------------------------------------------------------- main
def identify(block, name, mpn_index):
    """Return (lcsc_id, lcsc_field_name)."""
    props = get_props(block)
    field = next((k for k in props if "lcsc" in k.lower()), None)
    n = norm(name)
    for alias, pid in NAME_ALIASES.items():
        if n == norm(alias):
            return pid, field
    if n in mpn_index:
        return mpn_index[n], field
    for m, pid in mpn_index.items():          # e.g. "SS12D07VG4_C22435633"
        if len(m) >= 6 and n.startswith(m):
            return pid, field
    if field and re.fullmatch(r"C\d+", props[field].strip()):
        return props[field].strip(), field
    return None, field


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cart", help="LCSC cart export CSV - replaces parts.txt")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--no-prune", action="store_true")
    ap.add_argument("--refresh", action="store_true")
    a = ap.parse_args()
    dry = a.dry_run
    if dry:
        print("DRY RUN - nothing will be changed\n")

    if a.cart:
        if dry:
            print(f"Would replace parts.txt from {a.cart}")
        else:
            parts_from_cart(a.cart)

    print("Checking layout...")
    migrate_layout(dry)
    global SYM
    if dry and not SYM.exists() and (PROJECT / SYM.name).exists():
        SYM = PROJECT / SYM.name
    if not SYM.exists():
        sys.exit(f"Can't find {SYM}")

    wanted = read_parts()
    print(f"\n{len(wanted)} parts in parts.txt. Looking up LCSC data...")
    info = {pid: lcsc_info(pid, a.refresh) for pid in wanted}
    mpn_index = {norm(i["productModel"]): pid for pid, i in info.items() if i and i.get("productModel")}

    # ---- what's already in the library
    text = SYM.read_text(encoding="utf-8")
    have = {}
    for s, e, name in symbols(text):
        pid, _ = identify(text[s:e], name, mpn_index)
        if pid:
            have.setdefault(pid, name)

    # ---- import missing parts
    missing = [p for p in wanted if p not in have]
    failed = []
    if missing:
        print(f"\nImporting {len(missing)} new part(s): {', '.join(missing)}")
        if not dry:
            if not ensure_easyeda2kicad():
                failed += missing
                missing = []
            for k, pid in enumerate(missing):
                if k:
                    time.sleep(IMPORT_DELAY)
                print(f"  {pid}")
                res = import_part(pid)
                if res == "ratelimit":
                    print("  ! EasyEDA is rate-limiting (HTTP 403). Stopping imports - run again later.")
                    failed += missing[k:]
                    break
                if res == "fail":
                    failed.append(pid)
        text = SYM.read_text(encoding="utf-8")
    fix_model_paths(dry)

    # ---- update / prune symbols
    new_format = int((re.search(r"\(version\s+(\d+)\)", text) or [0, 0])[1]) >= 20231120
    all_fields = {k for pid in wanted if info.get(pid) for k in build_fields(pid, info[pid])}
    owned = (LEGACY_FIELDS | all_fields) - KEEP_PLACE - {"Description"}
    out, last = [], 0
    done, removed_syms, unknown = set(), [], []
    footprints_rc, footprints_used = set(), set()
    print("\nUpdating symbols...")
    for s, e, name in symbols(text):
        block = text[s:e]
        pid, lfield = identify(block, name, mpn_index)
        prefix = text[last:s]
        last = e
        if pid and pid not in wanted and not a.no_prune:
            out.append(re.sub(r"\n[ \t]*$", "", prefix))
            removed_syms.append((pid, name, block))
            continue
        out.append(prefix)
        if pid and pid not in wanted:
            out.append(block)
            continue
        if not pid:
            unknown.append(name)
        elif info.get(pid):
            fields = build_fields(pid, info[pid])
            if pid in done:
                print(f"  ! {name}: another symbol is already {pid}")
            # description field name differs between old (KiCad 6/7) and new formats
            desc_key = "Description" if new_format else "ki_description"
            other = "ki_description" if new_format else "Description"
            block = re.sub(r'(\(property\s+")' + other + '"', r"\g<1>" + desc_key + '"', block)
            for k, v in fields.items():
                block = set_field(block, desc_key if k == "Description" else k, v)
            block = set_field(block, lfield or "LCSC Part", pid)
            for k in owned - set(fields):
                block = remove_field(block, k)
            block = stack_fields(block, [k for k in fields if k not in KEEP_PLACE | {"Description"}]
                                 + [desc_key, "Datasheet", lfield or "LCSC Part"])
            ref = fields["Reference"]
            npins = len(PIN_RE.findall(block))
            addressable = "addressable" in categories(info[pid]).lower()
            if ref in ("R", "C") or (ref == "D" and not addressable):
                block = re.sub(r"\(pin\s+unspecified\s", "(pin passive ", block)
                if npins <= 2:
                    block = hide_pin_text(block, new_format)
            done.add(pid)
            print(f"  {pid:<10} {name:<32} {ref:<3} {fields['Value']}")
        else:
            print(f"  {pid:<10} {name:<32} (no LCSC data - left as is)")
            done.add(pid)
        fp = get_props(block).get("Footprint", "")
        if ":" in fp:
            footprints_used.add(fp.split(":", 1)[1])
            if pid and info.get(pid) and ref_prefix(info[pid]) in ("R", "C"):
                footprints_rc.add(fp.split(":", 1)[1])
        out.append(block)
    out.append(text[last:])
    if not dry:
        SYM.write_text("".join(out), encoding="utf-8", newline="\n")

    # ---- prune footprints & 3D models
    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M%S")
    trash = REMOVED / stamp
    moved = []

    def bin_it(path):
        moved.append(path.relative_to(LIB_DIR))
        if not dry:
            dest = trash / path.relative_to(LIB_DIR)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.move(str(path), str(dest))

    if removed_syms:
        if not dry:
            trash.mkdir(parents=True, exist_ok=True)
            (trash / "removed-symbols.txt").write_text(
                "\n\n".join(b for _, _, b in removed_syms), encoding="utf-8")
    if not a.no_prune:
        for f in sorted(PRETTY.glob("*.kicad_mod")):
            if f.stem not in footprints_used:
                bin_it(f)
        models = set()
        for f in PRETTY.glob("*.kicad_mod"):
            if dry and f.relative_to(LIB_DIR) in moved:
                continue
            if f.exists():
                for m in re.finditer(r'\(model\s+"?([^"\n)]+)', f.read_text(encoding="utf-8")):
                    models.add(Path(m.group(1).replace("\\", "/")).stem)
        for f in sorted(SHAPES.glob("*")):
            if f.is_file() and f.stem not in models:
                bin_it(f)

    # ---- silkscreen on R/C footprints
    for name in sorted(footprints_rc):
        f = PRETTY / f"{name}.kicad_mod"
        if f.exists():
            n = clean_silk(f, dry)
            if n:
                print(f"  silkscreen: removed {n} outline shape(s) from {name}")

    # ---- report
    print()
    for pid, name, _ in removed_syms:
        print(f"Removed symbol {name} ({pid}) - not in parts.txt")
    for p in moved:
        print(f"Removed {p} - no longer used")
    if removed_syms or moved:
        print(f"  (kept a copy in libraries/.removed/{stamp}/)" if not dry else "")
    for name in unknown:
        print(f"! {name}: can't tell which LCSC part this is - add an 'LCSC Part' field to it")
    for pid in failed:
        mpn = (info.get(pid) or {}).get("productModel", "?")
        print(f"! {pid} ({mpn}): couldn't be imported (see the log above). If EasyEDA has no model,"
              f" make the symbol by hand, name it '{mpn}'"
              f" (or give it an 'LCSC Part' field = {pid}), then run this again.")
    print(f"\n{len(done)} of {len(wanted)} parts in the library and up to date."
          + ("  (dry run)" if dry else ""))


if __name__ == "__main__":
    main()
