"""Translate the checked payment-path Core and compare it with the original release.

The caller pins and verifies both releases. This projection separately checks
the complete executable tree for record_one, including the precedence of
conservation errors over invalid payment and unknown-kind refusals.
"""
from copy import deepcopy
from pathlib import Path

if __package__:
    from . import carry_core, core_row, source
else:
    import carry_core
    import core_row
    import source

require = core_row.require


def pay_pattern(*, grouped=False):
    p = source.Pattern(source.record_one().params)
    t, kind, scheduled, collected, waived, count, ac, af, flags = p.args
    u8, u64, integer = source.U8, source.U64, source.integer

    def conserve():
        p.reject(p.binary("Gt", collected, p.binary("Sub", source.MAX, waived, u64)), 1)
        p.reject(p.binary("Ne", p.binary("Add", collected, waived, u64), scheduled), 1)

    bits = []
    for divisor in (1, 2, 4, 8):
        x = flags if divisor == 1 else p.binary("Div", flags, integer(divisor, u8), u8)
        bits.append(p.binary("Eq", p.binary("Rem", x, integer(2, u8), u8), integer(1, u8)))

    def missing(i):
        return p.let("Bool", {"Unary": {"op": "Not", "arg": bits[i]}})

    with p.when(p.binary("Eq", kind, integer(0, u8))):
        if grouped:
            p.reject(p.binary("Gt", collected, scheduled), 1)
            p.reject(p.binary("Ne", p.binary("Sub", scheduled, collected, u64), waived), 1)
        else:
            conserve()
        p.reject(bits[0], 2)
        p.reject(bits[1], 2)
        p.reject(missing(2), 2)
        p.reject(p.binary("Ne", count, integer(0)), 2)
        source.commit(p, t, 0, [scheduled, collected, waived], grouped=grouped)
    with p.when(p.binary("Eq", kind, integer(1, u8))):
        with p.when(p.binary("Ne", waived, integer(0))):
            conserve()
            p.result(integer(3, u8))
        p.reject(p.binary("Ne", scheduled, collected), 1)
        p.reject(missing(1), 3)
        p.reject(missing(0), 3)
        p.reject(bits[2], 3)
        p.reject(missing(3), 3)
        p.reject(p.binary("Eq", count, integer(0)), 3)
        p.reject(p.binary("Ne", ac, count), 3)
        p.reject(p.binary("Ne", af, collected), 3)
        source.commit(p, t, 4, [count, collected])
    conserve()
    p.result(integer(6, u8))
    return p


def compare(program, original):
    # Validate the new row routine. Substitute the old one only to reuse
    # the existing full helper, types and batch comparisons.
    fns = program["fns"].copy()
    row, old = fns[source.ONE], original["fns"][source.ONE]
    pattern = pay_pattern()
    for field in ("name", "params", "ret", "effects", "public", "test", "intrinsic",
                  "requires", "decreases"):
        source.expect("payment " + field, row[field], old[field])
    count = len(pattern.params)
    source.expect("payment arguments", [v["origin"] for v in row["locals"][:count]],
                  [v["origin"] for v in old["locals"][:count]])
    source.expect("payment locals", [(v["ty"], v["mutable"], v["ghost"]) for v in row["locals"]],
                  pattern.locals)
    source.expect("payment executable Core", source.executable(row["body"]), pattern.body)
    fns[source.ONE] = old
    carry_core.compare({**program, "fns": fns}, original)


def counterexamples(program, row):
    """A changed status or a checked arithmetic fault must be observable."""
    names, cases = [], []
    expected = source.canonical(pay_pattern().body)
    for name, site, op, values in [
        ("maintenanceOverflow", 18, "Eq", "0, 0, top, 1, 0, 0, 0, 4"),
        ("maintenanceCount", 32, "Eq", "0, 2, 1, 1, 0, 0, 0, 4"),
        ("paymentWaiver", 69, "Eq", "1, 2, 2, 0, 1, 1, 2, 11"),
        ("waiverOverflow", 72, "Eq", "1, 0, top, 1, 1, 1, top, 11"),
        ("waiverPriority", 76, "Eq", "1, 2, 1, 1, 1, 1, 1, 11"),
        ("paymentAmount", 80, "Eq", "1, 2, 1, 0, 1, 1, 1, 11"),
        ("assessment", 100, "Eq", "1, 2, 2, 0, 1, 1, 3, 11"),
        ("unknownOverflow", 128, "Eq", "2, 0, top, 1, 0, 0, 0, 0"),
        ("unknownPriority", 132, "Eq", "2, 1, 0, 0, 0, 0, 0, 0"),
    ]:
        altered = deepcopy(program)
        body = altered["fns"][source.ONE]["body"]
        binary = dict(core_row.sites(body))[site]["Let"]["rv"]["Binary"]
        require(binary["op"] != op, "no-op payment mutation")
        binary["op"] = op
        require(source.canonical(source.executable(body)) != expected, "unchanged payment pattern")
        changed = carry_core.CarryTranslation(altered).translate()["ROW"].replace("coreAdd ", "payAdd ")
        require(changed != row, "unchanged payment expression")
        cases.append(f"""
private def {name} (t : Totals) (r : Row) : Option (Totals × Nat) :=
  {changed}
example : ({name} emptyTotals ⟨{values}⟩).map Prod.snd ≠
    (payRecord emptyTotals ⟨{values}⟩).map Prod.snd := by decide +kernel
""")
        names.append(name)
    return "\n".join(cases), names


def generate(package: Path, baseline: Path, controls: bool):
    program, digest = carry_core.read(package)
    original, pinned = carry_core.read(baseline)
    require(pinned == source.CORE, "unrecognized baseline Core")
    compare(program, original)
    translation = carry_core.CarryTranslation(program)
    parts = translation.translate()
    previous = core_row.Translation(original).translate()
    for key in ("ENTRY", "ITERATION"):
        require(parts[key] == previous[key], "changed Core expression " + key)
    report = {
        "core": digest, "baseline": pinned,
        "sites": {program["fns"][fn]["name"]["name"]:
                  sum(fid == fn for fid, _ in translation.visited)
                  for fn in (translation.add, translation.row, translation.batch)},
        "bounds_checks": len(translation.bounds),
    }
    parts["ROW"] = parts["ROW"].replace("coreAdd ", "payAdd ")
    parts["ITERATION"] = parts["ITERATION"].replace("coreRecord ", "payRecord ")
    parts["CONTROLS"] = ""
    if controls:
        parts["CONTROLS"], report["controls"] = counterexamples(program, parts["ROW"])
    code = Path(__file__).with_name("PayCore.lean.in").read_text(encoding="utf-8")
    for key, value in parts.items():
        token = "@" + key + "@"
        require(code.count(token) == 1, "payment template token " + token)
        code = code.replace(token, value)
    return code, report
