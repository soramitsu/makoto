"""Relate the two released Core programs independently of instruction selection.

The caller checks the source, release and verifier pins. Only add_wide differs
in the reachable executable projection. Its two wrapping additions have
64-bit operands and return a word without an arithmetic-fault branch.
"""
from copy import deepcopy
import json
from pathlib import Path

if __package__:
    from . import core_row, source
else:
    import core_row
    import source

require = core_row.require


class CarryTranslation(core_row.Translation):
    def run(self, fn, env, block, end=None):
        if fn == self.add and block:
            stmt = block[0]
            binding = stmt["kind"].get("Let", {})
            rv = binding.get("rv")
            expr = rv.get("Binary", {}) if isinstance(rv, dict) else {}
            if expr.get("op") == "AddWrap":
                locals_ = self.program["fns"][fn]["locals"]
                indices = [binding["dst"], expr["lhs"].get("Copy"), expr["rhs"].get("Copy")]
                require(all(type(i) is int and 0 <= i < len(locals_) and
                            locals_[i]["ty"] == source.U64 for i in indices), "wrapping width")
                x, y = (core_row.operand(env, expr[k]) for k in ("lhs", "rhs"))
                self.visited.add((fn, stmt["site"]))
                env[binding["dst"]] = f"({x} + {y})"
                return self.run(fn, env, block[1:], end)
        return super().run(fn, env, block, end)


def read(package):
    raw = (package / "target/release" / source.PACKAGE).read_bytes()
    return json.loads(raw), source.digest("core", raw)


def carry_pattern():
    """Expected executable projection, before any symbolic execution."""
    p = source.Pattern([("x", source.WIDE, "Value"), ("v", source.U64, "Value")])
    x, v = p.args
    high = p.let(source.U64, {"Load": source.place(x, 0)})
    low = p.let(source.U64, {"Load": source.place(x, 1)})
    lo = p.binary("AddWrap", low, v, source.U64)
    carry = p.binary("Lt", lo, low)
    bit = p.local(source.U64)

    def put(value):
        return [{"Let": {"dst": bit["Copy"], "rv": {"Use": source.integer(value)}}}]

    p.body.append({"If": {"cond": carry, "then_block": put(1), "else_block": put(0)}})
    hi = p.binary("AddWrap", high, p.let(source.U64, {"Use": bit}), source.U64)
    with p.when(p.binary("Lt", hi, high)):
        p.result(p.let(source.OPTION, "None"))
    wide = p.struct(source.WIDE, hi, lo)
    p.result(p.let(source.OPTION, {"Some": wide}))
    return p


def compare(program, original):
    source.project(original)
    # Use the original helper just for checking the types and the unchanged
    # executable bodies. Check the new helper interface separately.
    fns = program["fns"].copy()
    candidate, old = fns[source.ADD], original["fns"][source.ADD]
    for field in ("name", "params", "ret", "effects", "public", "test", "intrinsic", "requires"):
        source.expect("carry " + field, candidate[field], old[field])
    p = carry_pattern()
    source.expect("carry arguments", [v["origin"] for v in candidate["locals"][:2]],
                  [v["origin"] for v in old["locals"][:2]])
    source.expect("carry locals", [(v["ty"], v["mutable"], v["ghost"]) for v in candidate["locals"]],
                  p.locals)
    source.expect("carry executable Core", source.executable(candidate["body"]), p.body)
    fns[source.ADD] = old
    source.project({**program, "fns": fns})


def counterexamples(program, add):
    """Keep the faults and ordinary refusals visible in each comparison."""
    names = []
    cases = []
    for name, site, op, args in [
        ("checkedLow", 6, "Add", "0 top 1"),
        ("zeroCarry", 7, "Le", "0 0 0"),
        ("checkedHigh", 15, "Add", "top top 1"),
        ("badRefusal", 16, "Le", "top top 0"),
    ]:
        altered = deepcopy(program)
        stmt = dict(core_row.sites(altered["fns"][source.ADD]["body"]))[site]
        expr = stmt["Let"]["rv"]["Binary"]
        require(expr["op"] != op, "no-op carry mutation")
        expr["op"] = op
        body = source.executable(altered["fns"][source.ADD]["body"])
        require(source.canonical(body) != source.canonical(carry_pattern().body),
                "accepted changed carry operation " + name)
        changed = CarryTranslation(altered).translate()["ADD"]
        require(changed != add, "unchanged carry expression")
        cases.append(f"""
private def {name} (hi lo v : Word) : Option (Option (Word × Word)) :=
  {changed}
example : {name} {args} ≠ carryAdd {args} := by decide +kernel
""")
        names.append(name)
    return "\n".join(cases), names


def generate(package: Path, baseline: Path, controls: bool):
    program, digest = read(package)
    original, pinned = read(baseline)
    require(pinned == source.CORE, "unrecognized baseline Core")
    compare(program, original)
    translation = CarryTranslation(program)
    parts = translation.translate()
    previous = core_row.Translation(original).translate()
    for key in ("ROW", "ENTRY", "ITERATION"):
        require(parts[key] == previous[key], "changed Core expression " + key)
    report = {
        "core": digest, "baseline": pinned,
        "sites": {program["fns"][fn]["name"]["name"]:
                  sum(fid == fn for fid, _ in translation.visited)
                  for fn in (translation.add, translation.row, translation.batch)},
        "bounds_checks": len(translation.bounds),
    }
    parts["ROW"] = parts["ROW"].replace("coreAdd ", "carryAdd ")
    parts["ITERATION"] = parts["ITERATION"].replace("coreRecord ", "carryRecord ")
    parts["CONTROLS"] = ""
    if controls:
        parts["CONTROLS"], report["controls"] = counterexamples(program, parts["ADD"])
    code = Path(__file__).with_name("CarryCore.lean.in").read_text(encoding="utf-8")
    for key, value in parts.items():
        token = "@" + key + "@"
        require(code.count(token) == 1, "carry template token " + token)
        code = code.replace(token, value)
    return code, report
