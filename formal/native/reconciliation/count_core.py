"""Project the count-first release against the frozen grouped package.

The independent patterns check the typed instructions before translation.
The interpreter retains column read order, bounds failures and argument order.
The package verifier and the imported grouped proof check the two releases.
"""
from copy import deepcopy
from pathlib import Path

if __package__:
    from . import grouped_core as grouped
else:
    import grouped_core as grouped

room, core_row, source = grouped.room, grouped.core_row, grouped.source
require = core_row.require
CORE = "sha256:4e2eaf72b018f3a10435b42e9caedf1e75e3f79d119817d746718cc2cc7fcf94"


def fast_call(text):
    require(text.count("roomCoreRecord ") == 1, "missing or duplicate fast call")
    return text.replace("roomCoreRecord ", "countRoomRecord ")


def project(program, previous):
    room.compare(program, previous, grouped=True, count_first=True)
    translation = grouped.GroupedTranslation(program)
    parts = translation.translate()
    baseline = grouped.GroupedTranslation(previous).translate()
    for key in ("ADD", "ROW", "HAS", "ROOM_ADD", "ENTRY", "SLOW"):
        require(parts[key] == baseline[key], "changed shared expression " + key)
    for key in ("ADD", "ROW", "HAS", "ROOM_ADD"):
        del parts[key]
    parts["SLOW"] = parts["SLOW"].replace("coreRecord ", "groupedRecord ")
    parts["FAST"] = fast_call(parts["FAST"])
    return parts, translation


def copy_body(program, fid):
    """Isolate one test without changing the archived Core or another control."""
    fs = program["fns"].copy()
    body = deepcopy(fs[fid]["body"])
    fs[fid] = {**fs[fid], "body": body}
    return {**program, "fns": fs}, dict(core_row.sites(body))


def negative_controls(program, previous, parts, bounds):
    tests, names = [], []

    def rejected(changed, fid, name):
        fn = program["fns"][fid]["name"]["name"]
        try:
            room.compare(changed, previous, grouped=True, count_first=True)
        except ValueError as error:
            require(str(error) == f"reconciliation {fn} executable Core changed",
                    f"wrong rejection for {name}: {error}")
        else:
            raise ValueError("accepted changed Core " + name)
        names.append(name)

    # Rebinding just a check, without its load, must also fail in the
    # interpreter. This exercises both loops and all sixteen bound tokens.
    for site in sorted(bounds):
        changed, ops = copy_body(program, source.BATCH)
        place = ops[site]["BoundsCheck"]["place"]
        column = place["local"]
        place["local"] = {1: 8, 8: 1, 2: 3}.get(column, 2)
        name = f"wrongBound{site}"
        rejected(changed, source.BATCH, name)
        try:
            grouped.GroupedTranslation(changed).translate()
        except ValueError as error:
            require(str(error) == "Core translation: read without matching bound",
                    f"wrong interpreter failure for {name}: {error}")
        else:
            raise ValueError("load accepted a different column's check " + name)

    # For well-typed changes, check a concrete difference inside Lean as
    # well as requiring rejection by the independent executable pattern.
    for name, site, op, row in [
        ("paymentKind", 15, "Ne", "payment"),
        ("paymentWaiver", 17, "Eq", "payment"),
        ("paymentCount", 42, "Ne", "payment"),
        ("paymentAssessment", 45, "Eq", "payment"),
        ("maintenanceKind", 61, "Ne", "maintenance"),
        ("maintenanceBorrow", 63, "Lt", "maintenance"),
        ("maintenanceDifference", 66, "Add", "maintenance"),
        ("amountPriority", 67, "Eq", "{ maintenance with w := 1, n := 1 }"),
        ("maintenanceCount", 70, "Eq", "{ maintenance with n := 1 }"),
        ("maintenanceFlag", 7, "Ne", "maintenance"),
    ]:
        changed, ops = copy_body(program, room.ROW)
        ops[site]["Let"]["rv"]["Binary"]["op"] = op
        rejected(changed, room.ROW, name)
        expr = grouped.GroupedTranslation(changed).translate()["ROOM_RECORD"]
        require(expr != parts["ROOM_RECORD"], "unchanged row expression " + name)
        tests.append(f"""
set_option linter.unusedVariables false in
private def {name} (t : Totals) (r : Row) (remaining : Word) : Option (Totals × Nat) :=
  {expr}
example : observed ({name} empty {row} 1) ≠
    observed (countRoomRecord empty {row} 1) := by decide +kernel
""")

    for name, shape, row in [
        ("missingCount", "{ single with count := 0 }", "payment"),
        ("missingScheduled", "{ single with scheduled := 0 }", "maintenance"),
        ("wrongCountArgument", "single", "maintenance"),
        ("wrongKindArgument", "single", "payment"),
        ("reverseRemaining", "single", "payment"),
    ]:
        changed, ops = copy_body(program, source.BATCH)
        args = ops[64]["Call"]["args"]
        if name in ("missingCount", "missingScheduled"):
            # Redirect both the check and the read to another u64 column.
            site = 47 if name == "missingCount" else 51
            ops[site]["BoundsCheck"]["place"]["local"] = 3
            ops[site + 1]["Let"]["rv"]["Load"]["local"] = 3
        elif name == "wrongCountArgument":
            args[5] = args[2]
        elif name == "wrongKindArgument":
            args[1] = args[8]
        else:
            op = ops[63]["Let"]["rv"]["Binary"]
            op["lhs"], op["rhs"] = op["rhs"], op["lhs"]
        rejected(changed, source.BATCH, name)
        expr = fast_call(grouped.GroupedTranslation(changed).translate()["FAST"])
        require(expr != parts["FAST"], "unchanged loop expression " + name)
        tests.append(f"""
set_option linter.unusedVariables false in
private def {name} (n : Lengths) (i : Word) (caller t : Totals) (r : Row) :
    Option (Exit Totals) :=
  {expr}
example : status ({name} {shape} 0 empty empty {row}) ≠
    status (countCoreFast {shape} 0 empty empty {row}) := by decide +kernel
""")
    return "".join(tests), names


def generate(package: Path, baseline: Path, controls=True):
    program, digest = room.carry_core.read(package)
    previous, pinned = room.carry_core.read(baseline)
    require(digest == CORE, "unexpected count-first Core")
    require(pinned == grouped.CORE, "unexpected grouped baseline Core")
    parts, translation = project(program, previous)
    report = {
        "core": digest, "baseline": pinned,
        "sites": {program["fns"][fn]["name"]["name"]:
                  sum(fid == fn for fid, _ in translation.visited)
                  for fn in room.patterns(grouped=True, count_first=True)},
        "bounds_checks": len(translation.bounds),
        "controls": [],
    }
    parts["CONTROLS"] = ""
    if controls:
        parts["CONTROLS"], report["controls"] = negative_controls(
            program, previous, parts, translation.bounds)
    code = Path(__file__).with_name("CountCore.lean.in").read_text(encoding="utf-8")
    for key, value in parts.items():
        token = "@" + key + "@"
        require(code.count(token) == 1, "count-first template token " + token)
        code = code.replace(token, value)
    return code, report
