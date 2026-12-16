"""Project the released add_room and record_room bodies to executable Lean.

Use the scalar Core interpreter for operands, arithmetic checks, assignments
and control flow. The typed patterns are checked separately. A failed call
or arithmetic check produces none, never a validation status.
"""
from pathlib import Path

if __package__:
    from . import delta_core as delta
else:
    import delta_core as delta

core, source = delta.core, delta.source
require, expect = core.require, source.expect
ADD, ROW = delta.ADD, delta.ROW


class RowTranslation(core.Translation):
    def run(self, fn, env, block, end=None):
        require(block and fn in (ADD, ROW), "unexpected delta row fallthrough")
        first, *rest = block
        tag, step = core.one(first["kind"])
        if tag != "Ghost":
            self.visited.add((fn, first["site"]))

        def resume():
            return self.run(fn, env, rest)

        if tag == "Return":
            value = core.operand(env, step["value"])
            if fn == ADD:
                return f"(some {delta.pair(value)})"
            return f"(some ({core.flatten(env[0])}, {value}))"
        if tag == "Let" and "Binary" in step["rv"]:
            expr = step["rv"]["Binary"]
            if expr["op"] == "AddWrap":
                ids = [step["dst"], expr["lhs"]["Copy"], expr["rhs"]["Copy"]]
                locals_ = self.program["fns"][fn]["locals"]
                require(fn == ADD and all(locals_[j]["ty"] == source.U64 for j in ids),
                        "unexpected wrapping addition")
                x, y = (core.operand(env, expr[k]) for k in ("lhs", "rhs"))
                env[step["dst"]] = f"({x} + {y})"
                return resume()
        if tag == "Call":
            require(fn == ROW and step["callee"] == {"Fn": ADD}, "unexpected row helper")
            (hi, lo), v = (core.operand(env, arg["Value"]) for arg in step["args"])
            pair = "sum" + str(first["site"])
            env[step["dst"]] = delta.limbs(pair)
            return f"((addCore {hi} {lo} {v}).bind (fun {pair} =>\n  {resume()}))"
        require(tag in ("Let", "If", "Assign", "Ghost"), "unsupported delta row statement")
        return super().run(fn, env, block, end)

    def expression(self, fid):
        fn = self.program["fns"][fid]
        args = ([("hi", "lo"), "v"] if fid == ADD else [core.totals("d"), *core.ROW, "remaining"])
        expect("delta row argument order", [p["local"] for p in fn["params"]], list(range(len(args))))
        result = self.run(fid, dict(enumerate(args)), fn["body"])
        expected = {(fid, site) for site, _ in core.sites(fn["body"])}
        require(self.visited == expected, "incomplete delta row translation")
        return result


def counterexamples(program, table):
    """Reject altered typed bodies and evaluate their behavioral differences."""
    tests, labels = [], []

    def altered(fid, name, site, replacement):
        edited, sites = delta.count.copy_body(program, fid)
        if isinstance(replacement, int):
            sites[site]["Call"]["args"][1]["Value"]["Copy"] = replacement
        else:
            sites[site]["Let"]["rv"]["Binary"]["op"] = replacement
        try:
            delta.check_function(edited, fid, table[fid])
        except ValueError as exc:
            expect("delta row rejection", str(exc),
                   "reconciliation " + table[fid][0] + " executable Core changed")
        else:
            raise ValueError("accepted changed delta row " + name)
        labels.append(name)
        return RowTranslation(edited).expression(fid)

    for name, site, op, args in [
        ("checkedLow", 6, "Add", "0 top 1"),
        ("zeroCarry", 7, "Le", "0 0 0"),
        ("wrappedHigh", 15, "AddWrap", "top top 1"),
    ]:
        expr = altered(ADD, name, site, op)
        tests.append(f"""
private def {name} (hi lo v : Word) : Option (Word × Word) :=
  {expr}
example : {name} {args} ≠ addCore {args} := by decide +kernel
""")
    for name, site, replacement, example in [
        ("paymentKind", 15, "Ne", "pay"),
        ("waivedPayment", 17, "Eq", "pay"),
        ("assessment", 45, "Eq", "pay"),
        ("paymentCounter", 52, "Sub", "pay"),
        ("creditQualifying", 55, 3, "pay"),
        ("creditPayment", 58, 5, "pay"),
        ("maintenanceBorrow", 63, "Lt", "maint"),
        ("amountPriority", 67, "Eq", "{ maint with w := 1, n := 1 }"),
        ("maintenanceCount", 70, "Eq", "maint"),
        ("maintenanceFlag", 7, "Ne", "maint"),
        ("creditCollected", 81, 4, "maint"),
        ("creditWaived", 84, 3, "maint"),
        ("unknownKind", 92, "Eq", "{ maint with k := 2 }"),
    ]:
        expr = altered(ROW, name, site, replacement)
        tests.append(f"""
private def {name} (d : Totals) (r : Row) : Option (Totals × Nat) :=
  {expr}
example : observed ({name} empty {example}) ≠
    observed (rowCore empty {example} 1) := by decide +kernel
""")
    return "".join(tests), labels


def generate(package: Path, baseline: Path):
    program, digest = delta.room.carry_core.read(package)
    previous, pinned = delta.room.carry_core.read(baseline)
    expect("delta Core", digest, delta.CORE)
    expect("count-first Core", pinned, delta.count.CORE)
    expect("delta row types", program["types"], previous["types"])
    table = delta.patterns()
    sites = {table[fid][0]: delta.check_function(program, fid, table[fid]) for fid in (ADD, ROW)}
    add, row = (RowTranslation(program).expression(fid) for fid in (ADD, ROW))
    tests, controls = counterexamples(program, table)
    text = Path(__file__).with_name("DeltaRow.lean.in").read_text(encoding="utf-8")
    for key, expression in (("ADD", add), ("ROW", row), ("CONTROLS", tests)):
        token = "@" + key + "@"
        require(text.count(token) == 1, "missing or repeated token " + token)
        text = text.replace(token, expression)
    return text, {"core": digest, "baseline": pinned, "sites": sites, "controls": controls}
