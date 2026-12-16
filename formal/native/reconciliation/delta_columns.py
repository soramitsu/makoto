"""Project the typed length checks and both loops' row arguments.

The input row describes the eight column values at index i. Each projected
load must use a bound token for that same column and index. The total shape
test precedes branch selection. The statements concern typed values, leaving
the connection to backing storage to a separate memory model.
"""
from pathlib import Path

if __package__:
    from . import delta_core as delta
else:
    import delta_core as delta

core, source, BATCH = delta.core, delta.source, delta.BATCH
require, expect = core.require, source.expect


class ColumnTranslation(core.Translation):
    def run(self, fn, env, block, end=None):
        if not block:
            return super().run(fn, env, block, end)
        tag, step = core.one(block[0]["kind"])
        if tag in ("Return", "Call"):
            self.visited.add((fn, block[0]["site"]))
            if tag == "Return":
                accepted, code = core.operand(env, step["value"])
                return f"(some ⟨{core.flatten(env[0])}, {accepted}, {code}⟩)"
            target, *args = step["args"]
            fast = self.callee == delta.ROW
            require(step["callee"] == {"Fn": self.callee} and len(args) == (9 if fast else 8)
                    and core.local(target["Mut"]) == self.acc, "batch row call")
            values = [core.operand(env, arg["Value"]) for arg in args]
            remaining = values.pop() if fast else None
            for j in (0, 7):
                values[j] = f"BitVec.ofNat 8 {values[j]}"
            row = "⟨" + ", ".join(values) + "⟩"
            return f"(some ({row}, {remaining}))" if fast else f"(some {row})"
        require(tag in ("Let", "BoundsCheck", "If", "Ghost"), "unsupported column operation")
        return super().run(fn, env, block, end)

    def translate(self):
        batch = self.program["fns"][BATCH]
        body = batch["body"]
        [self.acc] = [j for j, v in enumerate(batch["locals"])
                      if v["mutable"] and v["ty"] == source.TOTALS]
        [index] = [j for j, v in enumerate(batch["locals"])
                   if v["mutable"] and v["ty"] == source.SIZE]
        args = [core.totals("s"), *(core.Column("n." + field, value)
                                    for field, value in zip(core.COLUMNS, core.ROW))]
        keys = [a["local"] for a in batch["params"]]
        expect("column parameter order", keys, list(range(len(args))))
        env = dict(zip(keys, args))
        start = next(j for j, op in enumerate(body)
                     if op["kind"].get("Let", {}).get("dst") == self.acc)
        [fast] = [stmt for op in body[start:]
                  for stmt in op["kind"].get("If", {}).get("then_block", [])
                  if "While" in stmt["kind"]]
        [slow] = [op for op in body[start:] if "While" in op["kind"]]

        def reads(stmt, callee, before):
            self.callee = callee
            self.visited.add((BATCH, stmt["site"]))
            loop = stmt["kind"]["While"]

            def guard(locals_):
                test = core.operand(locals_, loop["cond"])
                return core.select(test, self.run(BATCH, locals_, loop["body"]), "none")

            return self.run(BATCH, before.copy(), loop["head"], guard)

        # The typed pattern fixes the intervening dispatch and initialization.
        # Only the fallthrough of all eight shape tests reaches either loop.
        def fallthrough(after):
            after[index] = "i"
            self.fast = reads(fast, delta.ROW, after)
            self.slow = reads(slow, source.ONE, after)
            return "none"

        shape = self.run(BATCH, env, body[:start], fallthrough)
        expected = {(BATCH, site) for site in (*range(40), *range(52, 72), *range(157, 176))}
        require(self.visited == expected and len(self.bounds) == 16, "incomplete column projection")
        return shape, self.fast, self.slow


def counterexamples(program, table, bounds):
    """Check the typed body, then exercise the translator on the changed input."""
    labels, tests = [], []

    def reject(edited, label):
        try:
            delta.check_function(edited, BATCH, table[BATCH])
        except ValueError as exc:
            expect("column rejection", str(exc),
                   "reconciliation record_batch executable Core changed")
        else:
            raise ValueError("accepted changed columns " + label)
        labels.append(label)

    # The bound token still refers to the original column. Redirect its load
    # to another column of the same type, or check a different row index.
    other = {1: 8, 8: 1, 2: 3}
    for site in sorted(bounds):
        for index in (False, True):
            edited, ops = delta.count.copy_body(program, BATCH)
            if index:
                ops[site]["BoundsCheck"]["index"]["Copy"] = 9
                label, why = f"lengthAsIndex{site}", "unproved checked index"
            else:
                place = ops[site+1]["Let"]["rv"]["Load"]
                place["local"] = other.get(place["local"], 2)
                label, why = f"crossedLoad{site+1}", "read without matching bound"
            reject(edited, label)
            try:
                ColumnTranslation(edited).translate()
            except ValueError as exc:
                expect(label, str(exc), "Core translation: " + why)
            else:
                raise ValueError("translated mismatched index or column " + label)

    # Drop one comparison at a time by reading a duplicate length. Each
    # concrete input has exactly one bad length, or exceeds the row limit.
    for j, field in enumerate(core.COLUMNS):
        edited, ops = delta.count.copy_body(program, BATCH)
        if j == 0:
            name, arg = "wrongLimit", "(lengths 65536)"
            ops[36]["Let"]["rv"]["Binary"]["rhs"] = source.integer(65536, source.SIZE)
        else:
            name, arg = f"missedLength{j}", "{ lengths 2 with " + field + " := 0 }"
            ops[5*j-4]["Let"]["rv"]["Len"]["local"] = other.get(j+1, 2)
        reject(edited, name)
        shape, _, _ = ColumnTranslation(edited).translate()
        tests.append(f"""
private def {name} (n : Lengths) (s : Totals) : Option (Outcome Totals) :=
  {shape}
example : ({name} {arg} empty).isSome ≠
    (shapeCore {arg} empty).isSome := by decide +kernel
""")

    # Duplicate a same-width operand at each position. The row's distinct
    # field values expose argument order independently of the row validator.
    for site, view, ty, original in [(71, "fastView", "(Row × Word)", "arguments"),
                                     (175, "slowView", "Row", "slowArguments")]:
        for j in range(1, 10 if site == 71 else 9):
            name = f"call{site}Arg{j}"
            edited, ops = delta.count.copy_body(program, BATCH)
            args = ops[site]["Call"]["args"]
            args[j] = {"Value": {"Copy": 9}} if j == 9 else args[other.get(j, 2)]
            reject(edited, name)
            _, fast, slow = ColumnTranslation(edited).translate()
            tests.append(f"""
private def {name} (n : Lengths) (i : Word) (r : Row) : Option {ty} :=
  {fast if site == 71 else slow}
example : {view} ({name} (lengths 3) 1 distinct) ≠
    {view} ({original} (lengths 3) 1 distinct) := by decide +kernel
""")
    return "".join(tests), labels


def generate(package: Path, baseline: Path):
    program, digest = delta.room.carry_core.read(package)
    previous, pinned = delta.room.carry_core.read(baseline)
    expect("delta Core", digest, delta.CORE)
    expect("count-first Core", pinned, delta.count.CORE)
    expect("delta column types", program["types"], previous["types"])
    table = delta.patterns()
    for fid in (BATCH, delta.ROW, source.ONE):
        delta.check_function(program, fid, table[fid])
    projection = ColumnTranslation(program)
    shape, arguments, slow = projection.translate()
    tests, controls = counterexamples(program, table, projection.bounds)
    text = Path(__file__).with_name("DeltaColumns.lean.in").read_text(encoding="utf-8")
    for key, expression in (("SHAPE", shape), ("ARGUMENTS", arguments),
                            ("SLOW", slow), ("CONTROLS", tests)):
        token = "@" + key + "@"
        require(text.count(token) == 1, "missing or repeated token " + token)
        text = text.replace(token, expression)
    return text, {"core": digest, "baseline": pinned,
                  "sites": {"record_batch": len(projection.visited)},
                  "bounds_checks": len(projection.bounds), "controls": controls}
