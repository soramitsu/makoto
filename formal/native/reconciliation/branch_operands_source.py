"""Read reached branch expressions from the two independent execution states."""
from collections import Counter
from enum import Enum

import z3 as z

if __package__:
    from . import decode_bodies as bodies, execute_bodies
    from . import isa_crosscheck, vector_sail
else:
    import decode_bodies as bodies
    import execute_bodies
    import isa_crosscheck, vector_sail

check = bodies.check
NAMES = {i: n for n, i in bodies.TARGETS.items() if 1 <= i <= 5}


def inputs(sail, snapshot, obs):
    raw = bodies.read(sail, 3 << 20, "no Sail source")
    check(bodies.digest(raw) == isa_crosscheck.SAIL_SHA256, "not the declared instruction source")
    text = raw.decode()
    model = vector_sail.model(snapshot)
    spans = vector_sail.boundaries(model)
    pairs = {}
    for i, name in NAMES.items():
        pair = bodies.extract(text, model, spans, execute_bodies.symbol(name))
        check([bodies.digest(s.encode()) for s in pair] ==
              obs["definitions"]["execution"][str(i)], "different branch definition")
        pairs[i] = pair
    return pairs


def literal(x, w):
    check(z.is_bv_value(x) and x.size() == w, "not a literal of the expected width")
    return x.as_long()


def matches(x, y):
    return z.is_expr(x) and x.eq(y)


def op(x, k):
    return z.is_app(x) and x.decl().kind() == k


def addition(x):
    check(op(x, z.Z3_OP_BADD) and x.num_args() == 2 and
          matches(x.arg(0), z.BitVec("pc", 64)), "expected addition to PC")
    return literal(x.arg(1), 64)


def relative(x, c):
    if c:
        check(op(x, z.Z3_OP_BAND) and x.num_args() == 2 and
              literal(x.arg(1), 64) == (1 << 64)-1, "invalid relative address mask")
        x = x.arg(0)
    return f"⟨{addition(x)}, {str(bool(c)).lower()}⟩"


def register(e):
    n, i, w = e
    check(n == "X_read" and type(i) is int and 0 <= i < 32 and
          type(w) is int and w in (32, 64), "invalid register read")
    return i, w, z.BitVec("reply_0", w)


def guard(e, test):
    """The unique producing call must supply this branch's Boolean input."""
    if e[0] == "ConditionHolds":
        check(len(e) == 2 and matches(test, z.Bool("test_0")), "different condition reply")
        return "flags", str(literal(e[1], 4))
    i, w, reply = register(e)
    for zero, pred in ((True, reply == 0), (False, z.Not(reply == 0))):
        if matches(test, pred):
            return "compare", f"{i} {w} {str(zero).lower()}"
    check(op(test, z.Z3_OP_EQ), "unknown guard")
    lhs, rhs = test.children()
    check(op(lhs, z.Z3_OP_EXTRACT) and matches(lhs.arg(0), reply), "different bit source")
    high, low = lhs.params()
    check(high == low and 0 <= low < w, "invalid tested bit")
    want = literal(rhs, 1)
    return "test", f"{i} {w} {low} {str(bool(want)).lower()}"


def program(paths, c):
    if () in paths:
        events, guards = paths[()]
        check(len(paths) == 1 and not guards, "unexpected decision")
        name, target, kind, conditional = events[-1]
        check(name == "BranchTo" and type(kind) is int and conditional is False, "invalid unconditional branch")
        if kind == 128:
            check(len(events) == 1, "unexpected direct branch effects")
            return f".jump {relative(target, c)}"
        if kind == 129:
            check(len(events) == 2, "unexpected call effects")
            n, i, w, link = events[0]
            check(n == "X_set" and type(i) is int and type(w) is int and
                  0 <= i < 32 and w in (32, 64), "invalid link register write")
            return f".call {relative(target, c)} {i} {w} {addition(link)}"
        check(kind == 130 and len(events) == 3, "unexpected return effects")
        i, w, reply = register(events[0])
        check(matches(target, reply), "return does not use X_read")
        n, bits = events[1]
        check(n == "BTypeNext", "missing branch type reset")
        if not c:
            check(op(bits, z.Z3_OP_ZERO_EXT) and bits.params() == [62], "bad type extension")
            bits = bits.arg(0)
        return f".ret {i} {w} {literal(bits, 64 if c else 2)}"
    check(set(paths) == {(False,), (True,)}, "unexpected conditional paths")
    events, guards = paths[(True,)]
    other, tests = paths[(False,)]
    check(len(events) == len(other) == 2 and len(guards) == len(tests) == 1,
          "unexpected conditional effects")
    op_name, args = guard(events[0], guards[0])
    check(guard(other[0], tests[0]) == (op_name, args), "different test on opposite arm")
    n, target, kind, flag = events[1]
    check(n == "BranchTo" and type(kind) is int and kind == 128 and flag is True, "different taken event")
    n, kind, flag = other[1]
    check(n == "BranchNotTaken" and type(kind) is int and kind == 128 and flag is True, "different fallthrough event")
    return f".{op_name} {relative(target, c)} {args}"


def read_pair(pair, tag, args):
    terms = bodies.EffectObservations()
    sides = [{}, {}]

    def record(bits, left, right):
        terms.record(bits, left, right)
        for c, state in enumerate([left, right]):
            check(bits not in sides[c], "duplicate branch path")
            sides[c][bits] = state.events, state.guards
    report = execute_bodies.compare(pair, NAMES[tag], args, emit=record)
    terms.save(tag, args)
    patterns, _, _, rows = terms.observed()
    return tuple(program(p, c) for c, p in enumerate(sides)), report, (patterns, rows)


RecordKind = Enum("RecordKind", "PRET PRETAA PRETAB")


class RecordFault(Exception):
    """Stop the Sail execution at a record helper assumed to raise."""


class Feature(execute_bodies.Execution):
    """Interpret the dispatch and control flow around opaque GCS helpers."""

    def __init__(self, text, c, tag, args, have, enabled, fault=False):
        super().__init__(text, c, NAMES[tag], args, ())
        self.have, self.enabled, self.fault = have, enabled, fault
        self.probes = []
        self.exception = False
        self.checks = []

    def read(self, key):
        if self.c and key == "have_exception":
            self.checks.append((len(self.events), self.exception))
            return self.exception
        for kind in RecordKind:
            if key == ("z" if self.c else "")+"GCSInstType_"+kind.name:
                return kind
        return super().read(key)

    def primitive(self, name, args):
        fn = name.removeprefix("z") if self.c else name
        if fn == "HaveGCS":
            check(not args, "unexpected feature argument")
            self.probes.append(("have", len(self.events)))
            return self.have
        if fn == "GCSPCREnabled":
            check(len(args) == 1 and matches(args[0], z.BitVec("el", 2)), "bad GCS EL")
            self.probes.append(("enabled", len(self.events)))
            return self.enabled
        if fn in ("AddGCSRecord", "LoadCheckGCSRecord", "GetCurrentGCSPointer", "SetCurrentGCSPointer"):
            self.events.append((fn, *args))
            if fn in ("AddGCSRecord", "LoadCheckGCSRecord") and self.fault:
                if not self.c:
                    raise RecordFault
                self.exception = True
            if fn == "LoadCheckGCSRecord":
                return z.BitVec("checked_target", 64)
            if fn == "GetCurrentGCSPointer":
                return z.BitVec("gcs_pointer", 64)
            return 0
        return super().primitive(name, args)


def active_events(state, tag, args):
    """Check operands independently of the ordinary, GCS-disabled program."""
    pc = z.BitVec("pc", 64)
    if tag == 4:
        target = pc + args[1]
        if state.c:
            target = target & ((1 << 64)-1)
        prefix = [("AddGCSRecord", pc+4)]
        tail = [("X_set", 30, 64, pc+4), ("BranchTo", target, 129, False)]
    else:
        bits = z.BitVecVal(0, 64) if state.c else z.ZeroExt(62, z.BitVecVal(0, 2))
        prefix = [("X_read", 30, 64),
                  ("LoadCheckGCSRecord", z.BitVec("reply_0", 64), RecordKind.PRET)]
        tail = [("GetCurrentGCSPointer",),
                ("SetCurrentGCSPointer", z.BitVec("gcs_pointer", 64)+8),
                ("BTypeNext", bits),
                ("BranchTo", z.BitVec("checked_target", 64), 130, False)]
    expected = prefix if state.fault else prefix+tail
    check([e[0] for e in state.events] == [e[0] for e in expected], "wrong active GCS event order")
    check(state.checks == ([(len(prefix), state.fault)] if state.c else []),
          "missing or misplaced GCS exception check")
    for actual, wanted in zip(state.events, expected, strict=True):
        check(len(actual) == len(wanted), "wrong GCS event arity")
        for x, y in zip(actual[1:], wanted[1:], strict=True):
            check(matches(x, y) if z.is_expr(y) else type(x) is type(y) and x == y,
                  "wrong active GCS argument to "+wanted[0])


def feature_check(pair, tag, args, baseline):
    # BL and RET are the only reached requests with a live GCS guard.
    queried = tag == 5 or (tag == 4 and args[0] == 129)
    profiles = [(False, False, False), (True, False, False), (True, True, False)]
    if queried:
        profiles.append((True, True, True))
    for c, text in enumerate(pair):
        for have, enabled, fault in profiles:
            state = Feature(text, c, tag, args, have, enabled, fault)
            try:
                returned = state.run(state.code)
            except RecordFault:
                check(fault and not c, "unexpected GCS raise")
            else:
                check(returned == c and (c or not fault), "unexpected GCS return")
            check(not state.guards and state.exception == (fault and c), "unexpected GCS path")
            # RET reads the return register before testing the feature.
            pos = int(tag == 5)
            expected = [("have", pos), ("enabled", pos)] if have else [("have", pos)]
            check(state.probes == (expected if queried else []), "unexpected GCS probes")
            if enabled and queried:
                active_events(state, tag, args)
            else:
                check(not state.checks and program({(): (state.events, state.guards)}, c) == baseline[c],
                      "different control stack projection")
    return int(queried)


def observed(pairs, obs):
    text = ["import BranchOperands", "", "namespace NiuePay.BranchOperands.Observed",
            "def rows : Nat → List (List Nat × Program × Program)"]
    sites = [(pc, w, tag, tuple(args)) for pc, w, _, _, tag, args in obs["requests"] if tag in NAMES]
    check(len(sites) == len({(pc, w) for pc, w, _, _ in sites}) == 116, "different branch sites")
    counts = Counter()
    requests = paths = probed = 0
    for i, name in sorted(NAMES.items()):
        rows = obs["execution"][name]
        check([tuple(row[0]) for row in rows] ==
              sorted({a for _, _, tag, a in sites if tag == i}), "different request inventory")
        table = []
        for args, n, hist in rows:
            (a, b), report, _ = read_pair(pairs[i], i, tuple(args))
            check(report == (n, hist), "stale path or event counts")
            if i in (4, 5):
                probed += feature_check(pairs[i], i, tuple(args), (a, b))
            requests += 1
            paths += n
            counts.update(hist)
            table.append(f"({args},{a},{b})")
        text.append(f"  | {i} => [\n    " + ",\n    ".join(table) + "]")
    check((requests, paths, probed) == (111, 196, 20), "different branch totals")
    text.extend(["  | _ => []", "end NiuePay.BranchOperands.Observed", ""])
    return "\n".join(text), dict(sites=len(sites), requests=requests, paths=paths,
                                 gcs_queries=probed, events=dict(counts))


def changed(text, old, new):
    check(old != new and text.count(old) == 1, "invalid changed-input anchor "+old)
    return text.replace(old, new)


def gcs_controls(pairs):
    """Mutate both bodies inside the source pins. Keep the inactive paths intact."""
    call = (129, 55488)
    ret = (130, 0, 30, 0, 0, 1)
    trials = [
        ("recordLink", 4, call,
         ("AddGCSRecord(PC_read() + 4)", "AddGCSRecord(PC_read() + 8)"),
         ("&zghz387101, INT64_C(4)", "&zghz387101, INT64_C(8)"),
         "wrong active GCS argument to AddGCSRecord"),
        ("noRecord", 4, call,
         ("AddGCSRecord(PC_read() + 4)", "PC_read()"),
         ("zAddGCSRecord(zgaz3215603)", "UNIT"),
         "wrong active GCS event order"),
        ("returnKind", 5, ret,
         ("inst_type = GCSInstType_PRET\n", "inst_type = GCSInstType_PRETAA\n"),
         ("zinst_type = zGCSInstType_PRET;", "zinst_type = zGCSInstType_PRETAA;"),
         "wrong active GCS argument to LoadCheckGCSRecord"),
        ("returnSource", 5, ret,
         ("LoadCheckGCSRecord(target,", "LoadCheckGCSRecord(PC_read(),"),
         ("zLoadCheckGCSRecord(ztarget,", "zLoadCheckGCSRecord(z_PC,"),
         "wrong active GCS argument to LoadCheckGCSRecord"),
        ("uncheckedReturn", 5, ret,
         ("target = LoadCheckGCSRecord(", "LoadCheckGCSRecord("),
         ("ztarget = zLoadCheckGCSRecord(", "zLoadCheckGCSRecord("),
         "wrong active GCS argument to BranchTo"),
        ("pointerStride", 5, ret,
         ("GetCurrentGCSPointer() + 8", "GetCurrentGCSPointer() + 16"),
         ("&zghz387564, INT64_C(8)", "&zghz387564, INT64_C(16)"),
         "wrong active GCS argument to SetCurrentGCSPointer"),
        ("pointerOrigin", 5, ret,
         ("GetCurrentGCSPointer() + 8", "PC_read() + 8"),
         ("zGetCurrentGCSPointer(UNIT)", "z_PC"),
         "wrong active GCS event order"),
        ("noLoad", 5, ret,
         ("target = LoadCheckGCSRecord(target, inst_type)", "target = PC_read()"),
         ("ztarget = zLoadCheckGCSRecord(ztarget, zinst_type)", "ztarget = z_PC"),
         "wrong active GCS event order"),
        ("noExceptionCheck", 4, call, None,
         ("if (have_exception)", "if (false)"), "missing or misplaced GCS exception check"),
        ("continueAfterCallFault", 4, call, None,
         ("goto end_block_exception_44186;", "zgsz3102511 = UNIT;"), "wrong active GCS event order"),
        ("continueAfterReturnFault", 5, ret, None,
         ("ztarget = zLoadCheckGCSRecord(ztarget, zinst_type);\n          if (have_exception)",
          "ztarget = zLoadCheckGCSRecord(ztarget, zinst_type);\n          if (have_exception && false)"),
         "wrong active GCS event order"),
    ]
    results = []
    for name, tag, args, left, right, reason in trials:
        original = pairs[tag]
        ordinary = read_pair(original, tag, args)
        for side in (("sail", "generated", "both") if left else ("generated",)):
            a, b = original
            if side in ("sail", "both"):
                a = changed(a, *left)
            if side in ("generated", "both"):
                b = changed(b, *right)
            check(read_pair((a, b), tag, args) == ordinary, "edit changed ordinary path "+name)
            try:
                feature_check((a, b), tag, args, ordinary[0])
            except ValueError as exc:
                check(str(exc) == reason, "wrong GCS rejection for "+name+": "+str(exc))
            else:
                raise ValueError("GCS edit survived: "+name)
            results.append((name, side))
    return results


def controls(pairs, obs):
    gcs_controls(pairs)
    # All edits occur after authenticating the inputs. The first four retain
    # exactly the same prior tree, expression templates and event counts.
    edits = [
        ("lostOffset", 2, (1, 1012),
         ("PC_read() + offset", "PC_read() + 0"),
         ("+ zoffset", "+ UINT64_C(0)")),
        ("badLink", 4, (129, 55488),
         ("X_set(30, 64) = PC_read() + 4", "X_set(30, 64) = PC_read() + 8"),
         ("&zghz387098, INT64_C(4)", "&zghz387098, INT64_C(8)")),
        ("invertedZero", 1, (64, 0, 264, 10),
         ("IsZero(operand1) == iszero", "not_bool(IsZero(operand1) == iszero)"),
         ("eq_bool(zgaz3216765, ziszzero)", "not(eq_bool(zgaz3216765, ziszzero))")),
        ("shiftedBit", 3, (0, 1, 32, 228, 17),
         ("operand[bit_pos]", "operand[1]"),
         ("zoperand.bits >> zbit_pos", "zoperand.bits >> INT64_C(1)")),
    ]
    lines = [
        "import BranchOperandsRun", "", "namespace NiuePay.BranchOperands.Controls",
        "open Trajectory.Dispatch (Origin)", "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 100000000",
        "private def run (o : Origin) (pc : Nat) (u : Program) := do",
        "  let es ← eval o (fun i => if i = 17 then 1 else 0) pc u",
        "  BranchCalls.retire pc es",
        "private def differs (req : SailFields.Call) (pc : Nat) (pair : Program × Program) : Bool :=",
        "  [Origin.sail, Origin.generated].all fun o =>",
        "    let bad := select o pair",
        "    match lookup o req with",
        "    | none => false",
        "    | some good =>",
        "      match run o pc good, run o pc bad with",
        "      | some a, some b => decide (a ≠ b ∧ plan pc bad ≠ Body.branches pc req)",
        "      | _, _ => false",
    ]
    details = {}
    for name, tag, args, left, right in edits:
        pair = pairs[tag]
        modified = changed(pair[0], *left), changed(pair[1], *right)
        good, hist, templates = read_pair(pair, tag, args)
        (a, b), events, prev = read_pair(modified, tag, args)
        check(hist == events and prev == templates and a != good[0] and b != good[1],
              "mutation does not exhibit the slot abstraction: "+name)
        pc, w = next((p, w) for p, w, _, _, t, v in obs["requests"] if t == tag and tuple(v) == args)
        lines.extend([f"private def {name} : Program × Program := ({a},{b})",
                      f"theorem reject_{name} :",
                      f"    (0x{pc:x},0x{w:x}) ∈ HiddenRegisters.sites ∧",
                      f"    Body.request .sail 0x{w:x} = some ({tag},{list(args)}) ∧",
                      f"    Body.request .generated 0x{w:x} = some ({tag},{list(args)}) ∧",
                      f"    differs ({tag},{list(args)}) 0x{pc:x} {name} = true := by decide +kernel",
                      f"#print axioms reject_{name}"])
        details[name] = dict(pc=pc, word=w, request=[tag, args], changed=[a, b], edits=[left, right])
    lines.extend(["end NiuePay.BranchOperands.Controls", ""])
    trials = [
        ("returnPc", 5, (130, 0, 30, 0, 0, 1),
         ("BranchTo(target,", "BranchTo(PC_read(),"),
         ("zghz387555, ztarget", "zghz387555, z_PC"), "return does not use X_read"),
        ("flippedCondition", 2, (1, 1012),
         ("ConditionHolds(condition)", "not_bool(ConditionHolds(condition))"),
         ("if (zgaz3215610)", "if (not(zgaz3215610))"), "different condition reply"),
        ("addressMask", 2, (1, 1012), None,
         ("0xFFFFFFFFFFFFFFFF", "0xFFFFFFFFFFFFFFFE"), "symbolic difference in BranchTo"),
        ("linkRegister", 4, (129, 55488), ("X_set(30,", "X_set(29,"), None,
         "different X_set argument"),
    ]
    refused = {}
    for name, tag, args, left, right, reason in trials:
        a, b = pairs[tag]
        modified = changed(a, *left) if left else a, changed(b, *right) if right else b
        try:
            read_pair(modified, tag, args)
        except ValueError as exc:
            check(reason in str(exc), "wrong rejection for "+name+": "+str(exc))
            refused[name] = str(exc)
        else:
            raise ValueError("mutation survived: "+name)
    return "\n".join(lines), details, refused


def _observer(mode, work):
    """Report Z3 terms and the two independent interpreters' observations."""
    import json
    import os
    from pathlib import Path

    def load(name):
        return json.loads((work/name).read_bytes())

    def emit(name, value):
        (work/name).write_bytes(bodies.canonical(value))

    if mode == "--project":
        args = load("options")
        obs = load("observations")
        pairs = inputs(Path(args["sail"]), Path(args["snapshot"]), obs)
        rows, counts = observed(pairs, obs)
        changed_rows, changed_sites, refused = controls(pairs, obs)
        emit("generated", {"BranchOperandsObserved": rows, "BranchOperandsControls": changed_rows})
        emit("metadata", dict(instrs64_sha256=isa_crosscheck.SAIL_SHA256,
                              snapshot_sha256=vector_sail.SNAPSHOT, armv9_c_sha256=vector_sail.MODEL,
                              z3=z.get_version_string(), per_side=counts,
                              execution={name: obs["definitions"]["execution"][str(tag)]
                                         for tag, name in NAMES.items()},
                              coordinated_edits=changed_sites, projection_rejections=refused))
        return

    check(mode == "--observe-controls", "unknown symbolic observation")
    def expression(node):
        if not isinstance(node, list):
            return node
        op, *parts = node
        args = list(map(expression, parts))
        if op == "var":
            return z.BitVec(*args)
        if op == "bool":
            return z.Bool(*args)
        if op == "val":
            return z.BitVecVal(*args)
        left, right = args
        if op == "bit":
            return z.Extract(left, left, right) == 1
        if op == "+":
            return left + right
        if op == "&":
            return left & right
        raise ValueError("unknown symbolic expression "+op)

    def observe(test, *args):
        try:
            return True, str(test(*args))
        except ValueError as error:
            return False, str(error)

    observations = []
    for c, cases in load("expressions"):
        paths = {}
        for bits, calls, tests in cases:
            paths[tuple(bits)] = ([tuple(map(expression, call)) for call in calls],
                                  list(map(expression, tests)))
        observations.append(observe(program, paths, c))
    for tag, args, pairs in load("features"):
        baseline = read_pair(tuple(pairs[0]), tag, tuple(args))[0]
        for pair in pairs:
            observations.append(observe(feature_check, tuple(pair), tag, tuple(args), baseline))

    pins = live = None
    if (work/"pins").exists():
        pins = (work/"pins").read_text().splitlines()
    if (work/"observations").exists():
        obs = load("observations")
        pairs = inputs(Path(os.environ["MAKOTO_TEST_SAIL_SOURCE"]),
                       Path(os.environ["MAKOTO_TEST_SAIL_SNAPSHOT"]), obs)
        _, counts = observed(pairs, obs)
        live = counts["gcs_queries"], gcs_controls(pairs)
    emit("transcript", [observations, pins, live])


if __name__ == "__main__":
    from pathlib import Path
    import sys
    check(len(sys.argv) == 3, "expected symbolic observation and directory")
    _observer(sys.argv[1], Path(sys.argv[2]))
