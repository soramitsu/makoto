"""Project both loops and all six reachable routines of a verified headroom release.

The caller verifies and pins both releases. Check every executable instruction
against independent typed patterns, then translate the actual instructions into
Lean. A failed subtraction, addition, bounds check or call has no successor.
"""
from copy import deepcopy
from pathlib import Path

if __package__:
    from . import carry_core, core_row, pay_core, source
else:
    import carry_core
    import core_row
    import pay_core
    import source

PAY = "sha256:b5e12f68865b0199ad9f35fbeab4a7ed77a954f93d7f940f4e7fe618c23e05ba"
HAS, ADD, ROW = 15, 16, 17
require, operand = core_row.require, core_row.operand
integer, place = source.integer, source.place
U8, U64, SIZE, WIDE = source.U8, source.U64, source.SIZE, source.WIDE


def direct_call(p, ty, callee, *values):
    # A call used directly by a condition or assignment has no extra Use.
    result = p.local(ty)
    p.body.append({"Call": {"callee": {"Fn": callee}, "dst": result["Copy"],
                            "args": [{"Value": v} for v in values], "ghost_args": []}})
    return result


def has_pattern():
    p = source.Pattern([("t", source.TOTALS, "Value"), ("len", SIZE, "Value")])
    t, length = p.args
    count = p.let(U64, {"Cast": {"arg": length, "to": "U64", "wrapping": False}})
    limit = p.binary("Sub", source.MAX, count, U64)
    for j, (_, ty) in enumerate(source.FIELDS):
        field = place(t, j)
        if ty == WIDE:
            field["proj"].append({"Field": 0})
        with p.when(p.binary("Gt", p.let(U64, {"Load": field}), limit)):
            p.result({"Const": {"Bool": False}})
    p.result({"Const": {"Bool": True}})
    return p


def add_pattern():
    p = source.Pattern([("x", WIDE, "Value"), ("v", U64, "Value")])
    x, v = p.args
    hi = p.let(U64, {"Load": place(x, 0)})
    lo = p.let(U64, {"Load": place(x, 1)})
    low = p.binary("AddWrap", lo, v, U64)
    carry = p.binary("Lt", low, lo)
    bit = p.local(U64)

    def put(value):
        return [{"Let": {"dst": bit["Copy"], "rv": {"Use": integer(value)}}}]

    p.body.append({"If": {"cond": carry, "then_block": put(1), "else_block": put(0)}})
    high = p.binary("Add", hi, p.let(U64, {"Use": bit}), U64)
    p.result(p.struct(WIDE, high, low))
    return p


def row_pattern(*, grouped=False, count_first=False):
    p = source.Pattern(source.record_one().params + [("remaining", SIZE, "Value")])
    t, k, s, c, w, n, ac, af, f, _ = p.args

    def conserve():
        p.reject(p.binary("Gt", c, p.binary("Sub", source.MAX, w, U64)), 1)
        p.reject(p.binary("Ne", p.binary("Add", c, w, U64), s), 1)

    def commit(counter, amounts):
        field = place(t, counter)
        p.assign(field, p.binary("Add", p.let(U64, {"Load": field}), integer(1), U64))
        for i, amount in enumerate(amounts, counter + 1):
            dest = place(t, i)
            old = p.let(WIDE, {"Load": dest})
            p.assign(dest, direct_call(p, WIDE, ADD, old, amount))
        p.result(integer(0, U8))

    bits = []
    for divisor in (1, 2, 4, 8):
        x = f if divisor == 1 else p.binary("Div", f, integer(divisor, U8), U8)
        bits.append(p.binary("Eq", p.binary("Rem", x, integer(2, U8), U8), integer(1, U8)))

    def missing(i):
        return p.let("Bool", {"Unary": {"op": "Not", "arg": bits[i]}})

    def maintenance():
        if grouped:
            p.reject(p.binary("Gt", c, s), 1)
            p.reject(p.binary("Ne", p.binary("Sub", s, c, U64), w), 1)
        else:
            conserve()
        if count_first:
            p.reject(p.binary("Ne", n, integer(0)), 2)
        p.reject(bits[0], 2)
        p.reject(bits[1], 2)
        p.reject(missing(2), 2)
        if not count_first:
            p.reject(p.binary("Ne", n, integer(0)), 2)
        commit(0, [s, c, w])

    def payment():
        with p.when(p.binary("Ne", w, integer(0))):
            conserve()
            p.result(integer(3, U8))
        p.reject(p.binary("Ne", s, c), 1)
        p.reject(missing(1), 3)
        p.reject(missing(0), 3)
        p.reject(bits[2], 3)
        p.reject(missing(3), 3)
        p.reject(p.binary("Eq", n, integer(0)), 3)
        p.reject(p.binary("Ne", ac, n), 3)
        p.reject(p.binary("Ne", af, c), 3)
        commit(4, [n, c])

    branches = [(0, maintenance), (1, payment)]
    for kind, emit in reversed(branches) if count_first else branches:
        with p.when(p.binary("Eq", k, integer(kind, U8))):
            emit()
    conserve()
    p.result(integer(6, U8))
    return p


def batch_pattern(*, count_first=False):
    p = source.Pattern(source.record_batch().params)
    caller, *columns = p.args
    length = p.let(SIZE, {"Len": place(columns[0])})
    for col in columns[1:]:
        with p.when(p.binary("Ne", p.let(SIZE, {"Len": place(col)}), length)):
            p.result(p.struct(source.OUTCOME, integer(0), integer(7, U8)))
    with p.when(p.binary("Gt", length, integer(65535, SIZE))):
        p.result(p.struct(source.OUTCOME, integer(0), integer(7, U8)))
    p.local(source.TOTALS, ghost=True)
    acc = p.let(source.TOTALS, {"Use": caller}, mutable=True)
    index = p.let(SIZE, {"Use": integer(0, SIZE)}, mutable=True)

    def finish(accepted, code):
        for i, (_, ty) in enumerate(source.FIELDS):
            p.assign(place(caller, i), p.let(ty, {"Load": place(acc, i)}))
        cast = p.let(U64, {"Cast": {"arg": accepted, "to": "U64", "wrapping": False}})
        p.result(p.struct(source.OUTCOME, cast, code))

    def loop(callee):
        stmt = {"head": [], "body": []}
        p.body.append({"While": stmt})
        with p.block(stmt["head"]):
            stmt["cond"] = p.binary("Lt", index, length)
        with p.block(stmt["body"]):
            args = [{"Mut": place(acc)}]
            # The Count fast loop loads n first but the row ABI is unchanged.
            order = (4, 0, 1, 2, 3, 5, 6, 7) if count_first and callee == ROW else range(8)
            values = {}
            for j in order:
                col, (_, ty) = columns[j], source.COLUMNS[j]
                token = p.local(SIZE)["Copy"]
                p.body.append({"BoundsCheck": {"dst": token, "index": index, "place": place(col)}})
                element = {"local": col["Copy"], "proj": [{"Index": token}]}
                values[j] = p.let(ty, {"Load": element})
            args.extend({"Value": values[j]} for j in range(len(columns)))
            if callee == ROW:
                args.append({"Value": p.binary("Sub", length, index, SIZE)})
            code = p.call(U8, callee, args)
            with p.when(p.binary("Ne", code, integer(0, U8))):
                finish(index, code)
            old = p.let(SIZE, {"Load": place(index)})
            p.assign(place(index), p.binary("Add", old, integer(1, SIZE), SIZE))
        finish(length, integer(0, U8))

    with p.when(direct_call(p, "Bool", HAS, acc, length)):
        loop(ROW)
    loop(source.ONE)
    return p


def patterns(*, grouped=False, count_first=False):
    require(not count_first or grouped, "count-first release needs grouped additions")
    return {
        source.ADD: ("add_wide", source.OPTION, carry_core.carry_pattern(), 0),
        source.ONE: ("record_one", U8, pay_core.pay_pattern(grouped=grouped), 0),
        source.BATCH: ("record_batch", source.OUTCOME, batch_pattern(count_first=count_first), 0),
        HAS: ("has_room", "Bool", has_pattern(), 1),
        ADD: ("add_room", WIDE, add_pattern(), 1),
        ROW: ("record_room", U8, row_pattern(grouped=grouped, count_first=count_first), 2),
    }


def compare(program, previous, *, grouped=False, count_first=False):
    for key in ("package", "types"):
        source.expect("headroom " + key, program[key], previous[key])
    for i, (name, result, p, req) in patterns(grouped=grouped, count_first=count_first).items():
        fn = program["fns"][i]
        source.expect(name + " index", [j for j, item in enumerate(program["fns"])
                      if item["name"] == source.qualified(name)], [i])
        source.expect(name + " interface",
                      [fn[k] for k in ("ret", "public", "test", "intrinsic", "effects", "decreases")]
                      + [len(fn["requires"])],
                      [result, i in (source.ONE, source.BATCH), False, None, [], [], req])
        source.expect(name + " params", fn["params"],
                      [{"local": j, "mode": mode} for j, (_, _, mode) in enumerate(p.params)])
        source.expect(name + " arguments", [v["origin"] for v in fn["locals"][:len(p.params)]],
                      [{"Source": {"name": key, "shadow": 0}} for key, _, _ in p.params])
        source.expect(name + " locals", [(v["ty"], v["mutable"], v["ghost"])
                      for v in fn["locals"]], p.locals)
        source.expect(name + " executable Core", source.executable(fn["body"]), p.body)


class RoomTranslation(carry_core.CarryTranslation):
    """Extend the same checked interpreter with two loop continuations."""

    def run(self, fn, env, block, end=None):
        if not block:
            return super().run(fn, env, block, end)
        first = block[0]
        tag, obj = core_row.one(first["kind"])
        site = first["site"]

        def resume():
            self.visited.add((fn, site))
            return self.run(fn, env, block[1:], end)

        if fn == HAS and tag == "Let" and "Load" in obj["rv"]:
            loc = obj["rv"]["Load"]
            value = env[loc["local"]]
            for proj in loc["proj"]:
                kind, j = core_row.one(proj)
                require(kind == "Field" and type(j) is int and isinstance(value, tuple)
                        and 0 <= j < len(value), "invalid headroom field")
                value = value[j]
            env[obj["dst"]] = value
            return resume()
        if tag == "Return" and fn in (HAS, ADD, ROW):
            self.visited.add((fn, site))
            if fn == HAS:
                value = obj["value"]["Const"]["Bool"]
                require(type(value) is bool, "nonboolean dispatch result")
                return "(some true)" if value else "(some false)"
            result = operand(env, obj["value"])
            if fn == ADD:
                hi, lo = result
                return f"(some ({hi}, {lo}))"
            return f"(some ({core_row.flatten(env[0])}, {result}))"
        if tag == "Call" and fn == ROW:
            require(obj["callee"] == {"Fn": ADD}, "unsupported room helper")
            (hi, lo), value = (operand(env, a["Value"]) for a in obj["args"])
            pair = f"pair{site}"
            env[obj["dst"]] = (pair + ".1", pair + ".2")
            return (f"((roomCoreAdd {hi} {lo} {value}).bind (fun {pair} =>\n  "
                    f"{resume()}))")
        if tag == "Call" and fn == self.batch:
            args = obj["args"]
            if obj["callee"] == {"Fn": HAS}:
                t, length = (operand(env, a["Value"]) for a in args)
                env[obj["dst"]] = "choice = true"
                return (f"((roomCoreHas {core_row.flatten(t)} {length}).bind "
                        f"(fun choice =>\n  {resume()}))")
            if obj["callee"] == {"Fn": ROW}:
                target = core_row.local(args[0]["Mut"])
                before = core_row.flatten(env[target])
                values = [operand(env, a["Value"]) for a in args[1:]]
                remaining = values.pop()
                for j in (0, 7):
                    values[j] = f"BitVec.ofNat 8 {values[j]}"
                row = "⟨" + ", ".join(values) + "⟩"
                env[target] = core_row.totals("next")
                env[obj["dst"]] = "code"
                return (f"(callRow (roomCoreRecord {before} {row} {remaining}) "
                        f"(fun next code =>\n  {resume()}))")
        if tag == "While" and fn == self.batch:
            self.visited.add((fn, site))
            # Keep the identity of the actual loop as part of the next phase.
            callers = [kind["Call"]["callee"]["Fn"] for _, kind in core_row.sites(obj["body"])
                       if "Call" in kind]
            require(callers in ([ROW], [self.row]), "unrecognised loop body")
            fast = callers == [ROW]
            require(fast not in self.loops, "duplicate continuation")
            self.loop = self.loops[fast] = (env.copy(), obj, block[1:])
            entry = self.guard(env, "entry")
            require(entry.count("(.more ") == 1, "ambiguous loop entry")
            return entry.replace("(.more ", "(.more " + ("true " if fast else "false "))
        return super().run(fn, env, block, end)

    def translate(self):
        fs = self.program["fns"]
        self.loops = {}
        [self.acc] = [i for i, v in enumerate(fs[self.batch]["locals"])
                      if v["mutable"] and v["ty"] == source.TOTALS]
        [self.index] = [i for i, v in enumerate(fs[self.batch]["locals"])
                        if v["mutable"] and v["ty"] == SIZE]
        parts = {}
        for key, fid, args in [
            ("ADD", source.ADD, [("hi", "lo"), "v"]),
            ("ROW", source.ONE, [core_row.totals("t"), *core_row.ROW]),
            ("HAS", HAS, [core_row.totals("t"), "count"]),
            ("ROOM_ADD", ADD, [("hi", "lo"), "v"]),
            ("ROOM_RECORD", ROW, [core_row.totals("t"), *core_row.ROW, "remaining"]),
            ("ENTRY", source.BATCH, [core_row.totals("t"), *(
                core_row.Column(f"n.{name}", value)
                for name, value in zip(core_row.COLUMNS, core_row.ROW))]),
        ]:
            # The existing AddWrap evaluator only runs on a checked wide helper.
            self.add = ADD if fid == ADD else source.ADD
            keys = [a["local"] for a in fs[fid]["params"]]
            require(keys == list(range(len(args))), "argument layout")
            parts[key] = self.run(fid, dict(zip(keys, args)), fs[fid]["body"])
        for fast, key in [(True, "FAST"), (False, "SLOW")]:
            self.loop = self.loops[fast]
            env = self.loop[0].copy()
            env[0], env[self.acc], env[self.index] = core_row.totals("caller"), core_row.totals("t"), "i"
            before = len(self.bounds)
            parts[key] = self.guard(env, "iteration")
            require(len(self.bounds) == before + 8, "incomplete bounds checks")
        expected = [(fn, site) for fn in patterns() for site, _ in core_row.sites(fs[fn]["body"])]
        require(self.visited == set(expected) and len(expected) == len(self.visited),
                "unvisited or duplicate site")
        return parts


def negative_controls(program, previous, parts):
    """Require projection rejection and a concrete distinguishing observation."""
    controls = []
    names = []
    for name, fid, site, change, key, signature, original, args, observe in [
        ("wrongThreshold", HAS, 27, "Le", "HAS", "(t : Totals) (count : Word) : Option Bool",
         "roomCoreHas", "zero 1", ""),
        ("checkedLow", ADD, 6, "Add", "ROOM_ADD", "(hi lo v : Word) : Option (Word × Word)",
         "roomCoreAdd", "0 top 1", ""),
        ("equalCarry", ADD, 7, "Le", "ROOM_ADD", "(hi lo v : Word) : Option (Word × Word)",
         "roomCoreAdd", "0 0 0", ""),
        ("waiverPriority", ROW, 57, "Eq", "ROOM_RECORD",
         "(t : Totals) (r : Row) (remaining : Word) : Option (Totals × Nat)",
         "roomCoreRecord", "zero { paymentRow with w := 1 } 1", ".map Prod.snd"),
        ("wrongAssessment", ROW, 81, "Eq", "ROOM_RECORD",
         "(t : Totals) (r : Row) (remaining : Word) : Option (Totals × Nat)",
         "roomCoreRecord", "zero paymentRow 1", ".map Prod.snd"),
        ("wrongEntry", source.BATCH, 36, "Le", "ENTRY",
         "(n : Lengths) (t : Totals) : Option RoomDispatch", "roomCoreEntry",
         "unitShape zero", ".map dispatchCode"),
        ("reverseRemaining", source.BATCH, 63, "swap", "FAST",
         "(n : Lengths) (i : Word) (caller t : Totals) (r : Row) : Option (Exit Totals)",
         "roomCoreFast", "unitShape 0 zero zero paymentRow", ".isSome"),
    ]:
        altered = deepcopy(program)
        block = altered["fns"][fid]["body"]
        op = dict(core_row.sites(block))[site]["Let"]["rv"]["Binary"]
        if change == "swap":
            op["lhs"], op["rhs"] = op["rhs"], op["lhs"]
        else:
            op["op"] = change
        try:
            compare(altered, previous)
        except ValueError as error:
            expected = f"reconciliation {patterns()[fid][0]} executable Core changed"
            require(str(error) == expected, f"wrong rejection for {name}: {error}")
        else:
            raise ValueError("accepted changed projection " + name)
        changed = RoomTranslation(altered).translate()[key]
        require(changed != parts[key], "no observable expression change " + name)
        controls.append(f"""
set_option linter.unusedVariables false in
private def {name} {signature} :=
  {changed}
example : ({name} {args}){observe} ≠ ({original} {args}){observe} := by decide +kernel
""")
        names.append(name)
    return "".join(controls), names


def generate(package: Path, baseline: Path, controls: bool):
    program, digest = carry_core.read(package)
    previous, pinned = carry_core.read(baseline)
    require(pinned == PAY, "unexpected payment Core")
    compare(program, previous)
    translation = RoomTranslation(program)
    parts = translation.translate()
    pay = carry_core.CarryTranslation(previous).translate()
    # PayCore checks the exact same fallback operations against the old release.
    for key, old in (("ADD", "ADD"), ("ROW", "ROW"), ("SLOW", "ITERATION")):
        require(parts[key] == pay[old], "changed fallback expression " + key)
    del parts["ADD"], parts["ROW"]
    parts["SLOW"] = parts["SLOW"].replace("coreRecord ", "payRecord ")
    report = {
        "core": digest, "baseline": pinned,
        "sites": {program["fns"][fn]["name"]["name"]:
                  sum(fid == fn for fid, _ in translation.visited) for fn in patterns()},
        "bounds_checks": len(translation.bounds),
        "controls": [],
    }
    parts["CONTROLS"] = ""
    if controls:
        parts["CONTROLS"], report["controls"] = negative_controls(program, previous, parts)
    code = Path(__file__).with_name("RoomCore.lean.in").read_text(encoding="utf-8")
    for key, value in parts.items():
        token = "@" + key + "@"
        require(code.count(token) == 1, "headroom template token " + token)
        code = code.replace(token, value)
    return code, report
