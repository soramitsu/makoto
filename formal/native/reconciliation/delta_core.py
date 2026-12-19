"""Check the seven executable Core bodies and project the fast publications.

The caller independently verifies the native releases. Exact typed patterns
check control flow, including the unchanged fallback. Only the guard, initial
state, merge helper and two publication blocks are projected to Lean. The
generated domain retains the counter checks and the merge preconditions.
"""
from pathlib import Path

if __package__:
    from . import count_core as count
else:
    import count_core as count

room, source, core = count.room, count.source, count.core_row
require, expect = core.require, source.expect
integer, place, direct = source.integer, source.place, room.direct_call
U8, U64, SIZE, WIDE = source.U8, source.U64, source.SIZE, source.WIDE
BATCH, HAS, ADD, MERGE, ROW = source.BATCH, room.HAS, room.ADD, 17, 18
CORE = "sha256:22057d9b6fd941ca33830f4387c0885f78b795d2df7fb15e63a1fae5f154bb0e"
RESERVE = 2 * 65535 + 2


def guard_pattern():
    p = room.has_pattern()
    # The three fixed limits test the high limbs only. Both receipt
    # counters and the two payment amounts keep their length-based limits.
    for field in (1, 2, 3):
        at = 2 + 3 * field
        expect("guard field", p.body[at]["Let"]["rv"]["Load"]["proj"],
               [{"Field": field}, {"Field": 0}])
        p.body[at + 1]["Let"]["rv"]["Binary"]["rhs"] = integer(2**64 - 1 - RESERVE)
    return p


def merge_pattern():
    p = source.Pattern([("x", WIDE, "Value"), ("d", WIDE, "Value")])
    x, d = p.args
    low = p.call(WIDE, ADD, [{"Value": x}, {"Value": p.let(U64, {"Load": place(d, 1)})}])
    hi = p.binary("Add", p.let(U64, {"Load": place(low, 0)}),
                  p.let(U64, {"Load": place(d, 0)}), U64)
    p.result(p.struct(WIDE, hi, p.let(U64, {"Load": place(low, 1)})))
    return p


def row_pattern():
    # Keep the exact count-first predicates and complete payment branch.
    # Replace the maintenance commit and regenerate the trailing locals.
    p = room.row_pattern(grouped=True, count_first=True)
    t, _, s, c, w, *_ = p.args
    branches = [stmt["If"] for stmt in p.body if "If" in stmt]
    maintenance = branches[1]
    block = maintenance["then_block"]
    cut = next(i for i, step in enumerate(block) if "Load" in step.get("Let", {}).get("rv", {}))
    del p.locals[block[cut]["Let"]["dst"]:]
    del block[cut:]
    del p.body[p.body.index({"If": maintenance}) + 1:]
    with p.block(block):
        for field, amount in ((2, c), (3, w)):
            target = place(t, field)
            p.assign(target, direct(p, WIDE, ADD, p.let(WIDE, {"Load": target}), amount))
        p.result(integer(0, U8))
    p.reject(p.binary("Gt", c, p.binary("Sub", source.MAX, w, U64)), 1)
    p.reject(p.binary("Ne", p.binary("Add", c, w, U64), s), 1)
    p.result(integer(6, U8))
    return p


def batch_pattern(*, schedule="residual"):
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

    def read(field, obj=acc):
        return p.let(source.FIELDS[field][1], {"Load": place(obj, field)})

    def cast(which):
        return p.let(U64, {"Cast": {"arg": which, "to": "U64", "wrapping": False}})

    def finish(fast, accepted, code):
        if fast:
            m, i = read(0), cast(index)
            paid = p.binary("Sub", read(4), start, U64)
            maintained = p.binary("Sub", i, paid, U64)
            p.assign(place(caller, 0), p.binary("Add", m, maintained, U64))
            delta = p.call(WIDE, MERGE, [{"Value": read(2)}, {"Value": read(3)}])
            p.assign(place(caller, 1), direct(p, WIDE, MERGE, read(1), delta))
            for field, initial in ((2, collected), (3, waived)):
                p.assign(place(caller, field), direct(p, WIDE, MERGE, initial, read(field)))
        for field in range(4 if fast else 0, len(source.FIELDS)):
            p.assign(place(caller, field), read(field))
        p.result(p.struct(source.OUTCOME, cast(accepted), code))

    def loop(fast):
        block = {"head": [], "body": []}
        p.body.append({"While": block})
        with p.block(block["head"]):
            block["cond"] = p.binary("Lt", index, length)
        with p.block(block["body"]):
            values = {}
            order = {"residual": (4, 0, 1, 2), "leading": (0, 4, 1, 2),
                     "collected": (0, 2, 1, 4)}[schedule]
            for j in (*order, 3, 5, 6, 7) if fast else range(8):
                token = p.local(SIZE)["Copy"]
                p.body.append({"BoundsCheck": {"dst": token, "index": index, "place": place(columns[j])}})
                item = {"local": columns[j]["Copy"], "proj": [{"Index": token}]}
                values[j] = p.let(source.COLUMNS[j][1], {"Load": item})
            args = [{"Mut": place(acc)}] + [{"Value": values[j]} for j in range(8)]
            if fast:
                args.append({"Value": p.binary("Sub", length, index, SIZE)})
            status = p.call(U8, ROW if fast else source.ONE, args)
            with p.when(p.binary("Ne", status, integer(0, U8))):
                finish(fast, index, status)
            old = p.let(SIZE, {"Load": place(index)})
            p.assign(place(index), p.binary("Add", old, integer(1, SIZE), SIZE))
        finish(fast, length, integer(0, U8))

    with p.when(direct(p, "Bool", HAS, acc, length)):
        start, collected, waived = read(4, caller), read(2), read(3)
        for field in (2, 3):
            p.assign(place(acc, field), p.struct(WIDE, integer(0), integer(0)))
        loop(True)
    loop(False)
    return p


def patterns():
    table = room.patterns(grouped=True, count_first=True)
    table.update({
        HAS: ("has_room", "Bool", guard_pattern(), 1),
        MERGE: ("merge_room", WIDE, merge_pattern(), 1),
        ROW: ("record_room", U8, row_pattern(), 2),
        BATCH: ("record_batch", source.OUTCOME, batch_pattern(), 0),
    })
    return table


def check_function(program, fid, pattern):
    name, result, p, requires = pattern
    fs = program["fns"]
    fn = fs[fid]
    expect(name + " index", [i for i, f in enumerate(fs) if f["name"] == source.qualified(name)], [fid])
    expect(name + " interface",
           [fn[k] for k in ("ret", "public", "test", "intrinsic", "effects", "decreases")]
           + [len(fn["requires"])],
           [result, fid in (source.ONE, BATCH), False, None, [], [], requires])
    expect(name + " params", fn["params"],
           [{"local": j, "mode": mode} for j, (_, _, mode) in enumerate(p.params)])
    expect(name + " arguments", [v["origin"] for v in fn["locals"][:len(p.params)]],
           [{"Source": {"name": key, "shadow": 0}} for key, _, _ in p.params])
    expect(name + " locals", [(v["ty"], v["mutable"], v["ghost"]) for v in fn["locals"]], p.locals)
    expect(name + " executable Core", source.executable(fn["body"]), p.body)
    sites = list(core.sites(fn["body"]))
    require(len(dict(sites)) == len(sites), "duplicate site in " + name)
    return len(sites)


def guard(block):
    """Conjoin the fallthrough conditions of the seven early false returns."""
    env = {0: core.totals("s"), 1: "n"}
    tests = []
    for item in block[:-1]:
        tag, step = core.one(item)
        if tag == "If":
            tests.append("¬(" + core.operand(env, step["cond"]) + ")")
            continue
        rv = step["rv"]
        if "Load" in rv:
            ref = rv["Load"]
            field = env[ref["local"]]
            for projection in ref["proj"]:
                field = field[projection["Field"]]
            env[step["dst"]] = field
        else:
            value, bound = core.evaluate(env, rv)
            if bound:
                tests.append(bound)
            env[step["dst"]] = value
    require(len(tests) == 8, "entry guard count")
    return " ∧\n    ".join(tests)


def pair(v):
    hi, lo = v
    return f"({hi}, {lo})"


def limbs(term):
    return term + ".1", term + ".2"


def project_block(block, env):
    """Execute a straight-line publication or merge, keeping arithmetic domains."""
    checks = []
    for item in block:
        tag, step = core.one(item)
        if tag == "Let":
            value, check = core.evaluate(env, step["rv"])
            if check:
                checks.append(check)
            env[step["dst"]] = value
        elif tag == "Assign":
            core.assign(env, step["place"], core.operand(env, step["src"]))
        elif tag == "Call":
            x, y = (core.operand(env, arg["Value"]) for arg in step["args"])
            if step["callee"]["Fn"] == ADD:
                # The complete add_room body is checked against room.add_pattern.
                call = f"(credit {pair(x)} {y})"
                checks.append(f"{x[0]} < top")
            else:
                require(step["callee"]["Fn"] == MERGE, "unknown publication helper")
                call = f"(coreMerge {pair(x)} {pair(y)})"
                checks.append(f"{x[0]}.toNat + {y[0]}.toNat < top.toNat")
            env[step["dst"]] = limbs(call)
        elif tag == "Return":
            return core.operand(env, step["value"]), checks
        else:
            raise ValueError("unexpected publication operation " + tag)
    return None, checks


def terms(program):
    def body(fid):
        return source.executable(program["fns"][fid]["body"])

    merged, high = project_block(body(MERGE), {0: limbs("x"), 1: limbs("d")})
    require(len(high) == 2, "merge checks")
    batch = body(BATCH)
    # The typed pattern fixes the initial copy, index, dispatch and both
    # loops. Follow the actual saved locals rather than restating their values.
    fast = batch[27]["If"]["then_block"]
    loop = next(i for i, stmt in enumerate(fast) if "While" in stmt)
    env = {0: core.totals("s")}
    require(project_block(batch[24:26] + fast[:loop], env) == (None, []), "unexpected entry guard")
    outputs = {"GUARD": guard(body(HAS)), "INITIAL": core.flatten(env[34]),
               "MERGE": pair(merged), "HIGH": " ∧\n    ".join(high)}
    iteration = fast[loop]["While"]["body"]
    [refusal] = [stmt["If"]["then_block"] for stmt in iteration if "If" in stmt]
    for key, block in (("REFUSAL", refusal), ("SUCCESS", fast[loop + 1:])):
        # The caller is untouched until one of these blocks. The checked
        # row helper has returned the current accumulator and a status.
        state = {**env, 9: "n", 34: core.totals("d"), 35: "i", 61: "rc"}
        (accepted, code), checks = project_block(block, state)
        require(len(checks) == 7, "missing counter or merge check")
        domain = " ∧\n    ".join(checks)
        expect("shared publication checks", domain, outputs.setdefault("DOMAIN", domain))
        outputs[key] = f"⟨{core.flatten(state[0])}, {accepted}, {code}⟩"
    return outputs


def negative_controls(program, table):
    """Test the typed checks directly without consulting any artifact hash."""
    rejected = []

    def edit(fid, site, label, path, value):
        changed, ops = count.copy_body(program, fid)
        keys = [int(k) if k.isdigit() else k for k in path.split(".")]
        target = ops[site]
        for key in keys[:-1]:
            target = target[key]
        require(target[keys[-1]] != value, "empty control " + label)
        target[keys[-1]] = value
        try:
            check_function(changed, fid, table[fid])
        except ValueError as exc:
            expect("rejection reason", str(exc),
                   "reconciliation " + table[fid][0] + " executable Core changed")
        else:
            raise ValueError("accepted changed Core " + label)
        rejected.append(label)

    for site in (7, 11, 15):
        edit(HAS, site, f"smallerReserve{site}", "Let.rv.Binary.rhs", integer(2**64 - RESERVE))
    edit(HAS, 10, "guardLow", "Let.rv.Load.proj.1.Field", 1)
    edit(ADD, 6, "checkedLow", "Let.rv.Binary.op", "Add")
    edit(MERGE, 0, "creditHigh", "Let.rv.Load.proj.0.Field", 0)
    edit(MERGE, 3, "ignoreCarry", "Let.rv.Load.local", 0)
    edit(MERGE, 5, "wrapHigh", "Let.rv.Binary.op", "AddWrap")
    edit(MERGE, 7, "repeatHigh", "Let.rv.Struct.fields.1.Copy", 7)
    edit(ROW, 84, "creditCollectedTwice", "Call.args.1.Value.Copy", 3)
    edit(BATCH, 45, "startFromMaintenance", "Let.rv.Load.proj.0.Field", 0)
    edit(BATCH, 47, "saveWrongOpening", "Let.rv.Load.proj.0.Field", 2)
    edit(BATCH, 49, "zeroScheduled", "Assign.place.proj.0.Field", 1)
    edit(BATCH, 50, "seedWaived", "Let.rv.Struct.fields.1", integer(1))
    edit(BATCH, 71, "wrongRowCount", "Call.args.5.Value.Copy", 48)
    edit(BATCH, 73, "rejectSuccess", "Let.rv.Binary.op", "Eq")
    edit(BATCH, 175, "fallbackWaiver", "Call.args.4.Value.Copy", 113)
    edit(BATCH, 180, "fallbackOverwrite", "Assign.place.proj.0.Field", 4)
    # Redirect each bound token to a different column of the same element
    # type. Its indexed load must still read the original column.
    for site, op in core.sites(program["fns"][BATCH]["body"]):
        if "BoundsCheck" in op:
            column = op["BoundsCheck"]["place"]["local"]
            other = {1: 8, 8: 1, 2: 3}.get(column, 2)
            edit(BATCH, site, f"wrongBound{site}", "BoundsCheck.place.local", other)
    for label, offset in (("refusal", 0), ("success", 53)):
        def change(site, suffix, path, value):
            edit(BATCH, site + offset, label + suffix, path, value)

        change(76, "WrongIndex", "Let.rv.Cast.arg.Copy", 9)
        change(78, "OpeningTwice", "Let.rv.Binary.lhs.Copy", 37)
        change(79, "AddPayments", "Let.rv.Binary.op", "Add")
        change(80, "WrapCount", "Let.rv.Binary.op", "AddWrap")
        change(83, "RepeatCollected", "Let.rv.Load.proj.0.Field", 2)
        change(84, "IgnoreWaived", "Call.args.1.Value.Copy", 38)
        change(87, "IgnoreDelta", "Call.args.1.Value.Copy", 39)
        change(90, "CrossCollected", "Call.args.0.Value.Copy", 39)
        change(93, "CrossWaived", "Call.args.0.Value.Copy", 38)
        change(94, "OverwriteScheduled", "Assign.place.proj.0.Field", 1)
        change(100, "OverwriteQualifying", "Assign.place.proj.0.Field", 5)
        change(101, "Accepted", "Let.rv.Cast.arg.Copy", 35 if offset else 9)
        change(102, "Status", "Let.rv.Struct.fields.1", integer(1, U8))
    return rejected


def generate(package: Path, baseline: Path):
    program, digest = room.carry_core.read(package)
    previous, pinned = room.carry_core.read(baseline)
    expect("maintenance delta Core", digest, CORE)
    expect("count-first Core", pinned, count.CORE)
    for key in ("package", "types"):
        expect("delta " + key, program[key], previous[key])
    room.compare(previous, previous, grouped=True, count_first=True)
    table = patterns()
    sites = {pat[0]: check_function(program, fid, pat) for fid, pat in table.items()}
    bounds = [site for site, op in core.sites(program["fns"][BATCH]["body"]) if "BoundsCheck" in op]
    report = {"core": digest, "baseline": pinned, "sites": sites, "bounds_checks": len(bounds),
              "controls": negative_controls(program, table)}
    text = Path(__file__).with_name("DeltaPublish.lean.in").read_text(encoding="utf-8")
    for key, expr in terms(program).items():
        token = "@" + key + "@"
        require(text.count(token) == 1, "missing or repeated token " + token)
        text = text.replace(token, expr)
    return text, report

