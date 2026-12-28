#!/usr/bin/env python3
"""Check the managed scratch cells in the 97 reached C bodies.

The C model is read as data. The path readers select instructions.
A separate checker enforces the lifetime of each scratch cell, including
the local tuple copies and managed arguments borrowed by execute calls.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

if __package__:
    from . import nofold_helpers
else:
    import nofold_helpers

if __package__:
    from . import decode_bodies, decode_syntax, execute_bodies
    from . import hidden_dispatch, trajectory, vector_hidden
    from .path_evidence import check, digest, read_regular
else:
    import decode_bodies
    import decode_syntax
    import execute_bodies
    import hidden_dispatch
    import trajectory
    import vector_hidden
    from path_evidence import check, digest, read_regular


# I is sail_int, B is lbits, A and M are the adder and mask tuples.
# An underscore is an unmanaged argument. '&' binds the output slot.
MANAGED = {"sail_int": "I", "lbits": "B"}
TUPLES = {"ztuple_z8z5bvzCz0z5bv4z9": "A", "ztuple_z8z5bvzCz0z5bvz9": "M"}
SHAPES = {
    "RECREATE:sail_int": "&I", "RECREATE:lbits": "&B",
    **{op+":"+ty: "&"+t for ty, t in TUPLES.items() for op in ("CREATE", "KILL")},
}
for shape, keys in (
    ("&ABB_", "zAddWithCarry"), ("&M____I", "zDecodeBitMasks"),
    ("&I_", "CONVERT_OF:sail_int:mach_int"), ("&II", "COPY:sail_int z__id"),
    ("&III", "add_int ediv_int max_int min_int mult_int shl_int sub_int z_shl_int_general zfdiv_int"),
    ("&IB", "sail_signed sail_unsigned zHighestSetBit"), ("&IB_", "zasl_Int"),
    ("&B__", "CONVERT_OF:lbits:sbits"), ("&B___", "CONVERT_OF:lbits:fbits"),
    ("&BB", "COPY:lbits not_bits"), ("&BBB", "and_bits append or_bits xor_bits"),
    ("&BBI", "add_bits_int replicate_bits shiftl sign_extend zROR zero_extend"),
    ("&BBII", "vector_subrange_lbits zElem_read"),
    ("&BBIIB", "vector_update_subrange_lbits zElem_set"),
    ("&BI", "UNDEFINED:lbits zOnes zZeros z__UNKNOWN_bits"),
    ("&BIII", "zVpart_read zinteger_subrange"), ("&BI_", "zV_read"), ("&BI_II", "zExtendReg"),
    ("&B_I_", "zMem_read"), ("&B_I__", "zMem_read__1"),
    ("B", "zIsZero zIsZeroBit"), ("B_", "CONVERT_OF:fbits:lbits CONVERT_OF:sbits:lbits"),
    ("B__", "zBranchTo"), ("I", "CONVERT_OF:mach_int:sail_int"),
    ("II", "eq_int gt gteq lt lteq zneq_int"), ("IIIB", "zVpart_set"), ("I_", "zX_read"),
    ("I_B", "zV_set"), ("I_I_", "zShiftReg"), ("I_I__", "zAArch64_SetLSInstructionSyndrome"),
    ("I__", "zX_set"), ("_B_", "zReduce"), ("_I_B", "zMem_set"), ("_I__B", "zMem_set__1"),
    ("_I____", "zFPToFixed zFixedToFP"),
):
    for key in keys.split():
        SHAPES[key] = shape

IN_PLACE = {"add_int", "max_int", "min_int", "not_bits", "zElem_set"}
IDENT = re.compile(rb"\bzghz[0-9]+\b")
STATIC = re.compile(r"^(sail_int|lbits|struct zAccessDescriptor|struct zFPCRType) (zghz\d+);$", re.M)


def lifecycle(front, tail, name):
    """Declarations and the complete startup and finish functions of one body."""
    declarations = STATIC.findall(front)
    slots = {n: MANAGED[t] for t, n in declarations if t in MANAGED}
    shadows = {n: t for t, n in declarations if t not in MANAGED}
    check(slots and len(slots)+len(shadows) == len(declarations), "repeated static cell")
    declared = "".join(f"{t} {n};\n" for t, n in declarations)
    check(front.split("\n\n", 1)[1].startswith(declared+"\nvoid startup_"+name+"(void)\n"),
          "noncontiguous scratch declarations")
    for raw, fn, macro, order in ((front, "startup", "CREATE", declarations),
                                  (tail, "finish", "KILL", reversed(declarations))):
        lines = "".join(f"  {macro}({t})(&{n});\n" for t, n in order if t in MANAGED)
        expected = f"void {fn}_{name}(void)\n{{\n{lines}}}"
        check(" ".join(raw.split()).count(" ".join(expected.split())) == 1, f"different {fn} for {name}")
    return slots, shadows


def hooks(model, name, prefix):
    start = model.index(b"\nvoid model_"+name+b"(void)\n{")
    body = model[start:model.index(b"\n}", start)]
    calls = list(re.finditer(rb"(?m)^  "+prefix+rb"_(z\w+)\(\);$", body))
    check(len(calls) == body.count(prefix+b"_z"), "unrecognized model lifetime call")
    check(calls and not re.search(rb"\b(?:if|goto|switch|while|return|for)\b", body[:calls[-1].end()]),
          "conditional initialization or shutdown")
    return Counter(x[1].decode() for x in calls)


def layout(model, functions, spans=None):
    if spans is None:
        spans = vector_hidden.boundaries(model)
    init = hooks(model, b"init", b"startup")
    fini = hooks(model, b"fini", b"finish")
    expected = Counter()
    result = {}
    for name, text in functions.items():
        start, end = spans[name.encode()]
        check(text.encode() == model[start:end], "wrong C body "+name)
        begin = model.rfind(b"\nunit ", 0, start)+1
        close = model.index(b"\n}", end)+2
        front = model[begin:start].decode()
        tail = model[end:close].decode()
        check(front.startswith("unit "+name+"("), "missing generated prototype")
        check(init[name] == fini[name] == 1, "missing or repeated model lifetime hook")
        slots, shadows = lifecycle(front, tail, name)
        refs = Counter(IDENT.findall(model[begin:close]))
        check(refs.keys() == {k.encode() for k in slots.keys() | shadows.keys()},
              "foreign or undeclared scratch reference")
        check(expected.keys().isdisjoint(refs), "shared temporary between routines")
        expected.update(refs)
        result[name] = slots, shadows
    # No occurrence of these names outside their respective declaration,
    # initialization, own body and shutdown interval in the pinned C.
    actual = Counter(m[0] for m in IDENT.finditer(model) if m[0] in expected)
    check(actual == expected, "nonlocal use of selected scratch names")
    return result


def header(text):
    line = text.splitlines()[0]
    check(line.startswith("unit z") and line.endswith(")"), "unsupported procedure header")
    name, args = line[5:-1].split("(")
    args = [token.rsplit(" ", 1) for token in args.split(", ")]
    formals = {v: MANAGED[ty] for ty, v in args if ty in MANAGED}
    return name, formals, "".join(MANAGED.get(ty, "_") for ty, _ in args)


def locals_of(text, slots, shadows):
    """Bind each identifier to the enclosing struct declaration.

    A descriptor or FPCR shadowing a static name is an ordinary local
    struct. It has no dynamic payload in the selected functions.
    """
    tokens = decode_syntax.Reader(text, True).tokens
    seen, tuples, stack = set(), {}, []
    for i, t in enumerate(tokens):
        if t == "{":
            stack.append(set())
        elif t == "}":
            stack.pop()
        elif t in slots:
            check(tokens[i-1] not in MANAGED and tokens[i+1] != ";", "managed cell is shadowed")
        elif t in shadows or t in tuples or (i > 1 and tokens[i-2] == "struct" and tokens[i-1] in TUPLES):
            if tokens[i-2] == "struct":
                check(t not in seen and tokens[i+1] == ";", "duplicate C local")
                if t in shadows:
                    check(shadows[t] == "struct "+tokens[i-1], "incorrect shadow type")
                else:
                    tuples[t] = TUPLES[tokens[i-1]]
                seen.add(t)
                stack[-1].add(t)
            else:
                check(any(t in block for block in stack), "out of scope local "+t)
    check(not stack and seen == shadows.keys() | tuples.keys(), "missing struct declaration")
    return tuples


class Body:
    """Attach reads and ordered destination updates to each C instruction."""

    def __init__(self, text, slots, shadows, targets):
        self.text = text
        self.name, self.borrow, _ = header(text)
        self.slots = slots
        self.local = locals_of(text, slots, shadows)
        self.cells = slots | self.local | self.borrow
        check(len(self.cells) == len(slots)+len(self.local)+len(self.borrow), "shadowed operand")
        self.targets = targets
        _, _, self.code = decode_syntax.parse(text, True)
        self.ops = [self.statement(i) for i in self.code]
        resets = Counter(n for row in self.ops for op, n in row if op == "reset")
        check(resets == Counter(slots.keys()), "missing or repeated RECREATE site")

    def statement(self, ins):
        op, *args = ins
        log = []
        if op == "declare":
            name, ty = args
            if name in self.cells:
                check(name in self.local and TUPLES.get(ty.removeprefix("struct:")) == self.local[name],
                      "invalid declaration "+name)
                log.append(("declare", name))
        elif op in ("test", "return", "eval", "assign"):
            if op == "assign":
                check(args[0].split(".")[0] not in self.cells, "unmanaged copy to cell")
            v = self.expr(args[1] if op == "assign" else args[0], log, op == "eval")
            check(v == "_", "managed C value used outside helper")
        else:
            check(op == "jump", "unexpected generated statement")
        return log

    def expr(self, node, log, allow_write=False):
        op, *args = node
        if op == "var":
            name, _, field = args[0].partition(".")
            if name not in self.cells:
                return "_"
            t = self.cells[name]
            log.append(("read", name))
            if t in ("A", "M"):
                check(field in ("ztup0", "ztup1"), "invalid tuple access")
                return "_" if t == "A" and field == "ztup1" else "B"
            check(not field, "unexpected direct access to managed storage")
            return t
        if op in ("lit", "string"):
            return "_"
        if op == "call":
            fn, operands = args
            dest = None
            kind = ""
            if operands and operands[0][0] == "ref":
                check(allow_write, "nested destination")
                dest, operands = operands[0][1], operands[1:]
                if dest not in self.cells:
                    check(fn in ("CREATE:zexception", "KILL:zexception", "zError_Undefined", "zError_See"),
                          "unbound scratch address "+dest)
                    log.append(("exception", dest))
                    return "_"
                check(dest not in self.borrow, "write to borrowed cell")
                kind = "&" + self.cells[dest]
            start = len(log)
            kind += "".join(self.expr(arg, log) for arg in operands)
            expected = self.targets.get(fn, SHAPES.get(fn))
            if fn == "undefined_int" and nofold_helpers.enabled():
                expected = "&I_"
            if expected is not None:
                check(kind == expected, f"wrong managed types for {fn}: {kind} vs {expected}")
            else:
                check(set(kind) <= {"_"} and not fn.startswith("zexecute_"), "unknown signature "+fn)
            if fn in self.targets:
                borrowed = []
                for tag, arg in zip(kind, operands, strict=True):
                    if tag in ("I", "B"):
                        check(arg[0] == "var" and arg[1] in self.slots, "invalid borrowed argument")
                        borrowed.append(arg[1])
                        log.append(("lend", arg[1]))
                check(len(set(borrowed)) == len(borrowed), "shared managed actuals")
                log.append(("enter", fn))
            if dest is not None:
                action = {"CREATE": "create", "RECREATE": "reset", "KILL": "kill"}.get(
                    fn.partition(":")[0], "write")
                uses = log[start:].count(("read", dest))
                if uses:
                    check(uses == 1 and fn in IN_PLACE and operands[0] == ("var", dest),
                          "unsafe overlapping arguments "+fn)
                    log.append(("in_place", fn))
                log.append((action, dest))
            return "_"
        # Short-circuit effects and addresses in arithmetic are outside
        # this check. The generator lowers the selected tests to branches.
        check(op in ("not", "&", "|", ">>", "<<", "+", "-", "*", "==", "!=", "<", ">",
                     "<=", ">="), "unrecognized managed expression "+op)
        for x in args:
            check(self.expr(x, log) == "_", "untyped scratch operand")
        return "_"


class PathState:
    """The existing readers fetch only statements on the chosen path.

    A fresh invocation starts with all prior scratch *values* unavailable.
    Each loop iteration encounters the actual reset sites again.
    """

    def __init__(self, body):
        self.body = body
        self.ready = set(body.borrow)
        self.pending = set()
        self.declared = set()
        self.calls = []
        self.in_place = Counter()
        self.counts = Counter()
        self.used = set()
        self.trace = []

    def __len__(self):
        return len(self.body.code)

    def __getitem__(self, i):
        self.trace.append(i)
        for op, name in self.body.ops[i]:
            self.apply(op, name)
        return self.body.code[i]

    def apply(self, op, name):
        self.counts[op] += 1
        if op == "declare":
            check(name not in self.declared, "unretired tuple declaration")
            self.declared.add(name)
        elif op == "create":
            check(name in self.declared and name not in self.ready | self.pending, "duplicate CREATE")
            self.pending.add(name)
        elif op == "kill":
            check(name in self.ready and name in self.declared, "unmatched tuple KILL")
            self.ready.remove(name)
            self.declared.remove(name)
        elif op == "reset":
            check(name in self.body.slots and name not in self.pending, "bad reset")
            self.ready.discard(name)
            self.pending.add(name)
            self.used.add(name)
        elif op == "write":
            check(name in self.pending or name in self.ready, "no preceding reset or creation")
            self.pending.discard(name)
            self.ready.add(name)
        elif op == "read":
            check(name in self.ready, "read before definition or after retirement "+name)
            if name in self.body.borrow:
                self.counts["borrowed_reads"] += 1
        elif op == "in_place":
            self.in_place[name] += 1
        elif op == "lend":
            check(name in self.ready, "unready managed argument")
        elif op == "enter":
            self.calls.append(name)
        else:
            raise ValueError("reached exceptional scratch use")

    def finish(self, target=None):
        check(not self.pending and not self.declared, "unfilled scratch or live local tuple")
        check(self.calls == ([target] if target else []), "incorrect nested execution call")
        check(self.ready == self.used | self.body.borrow.keys(), "unexpected live cells")


class Evidence:
    def __init__(self):
        self.functions = set()
        self.used = set()
        self.counts = Counter()
        self.aliases = Counter()
        self.digest = sha256()

    def record(self, trace, key, target=None):
        trace.finish(target)
        self.functions.add(trace.body.name)
        self.used.update(trace.used)
        self.counts.update(trace.counts)
        self.counts["paths"] += 1
        self.aliases.update(trace.in_place)
        self.digest.update(trajectory.canonical([trace.body.name, key, trace.trace]))

    def report(self):
        return dict(functions=len(self.functions), distinct_cells=len(self.used),
                    counts=dict(self.counts), in_place=dict(self.aliases),
                    path_sha256=self.digest.hexdigest())


def trace_input(body, fields, args, *, probe=False):
    parsed = decode_syntax.parse(body.text, True)
    check(parsed[2] == body.code, "different decoder syntax")
    return ("probe" if probe else None), parsed, fields, args


def trace_state(body, observation):
    target, values, indices = observation
    path = PathState(body)
    for i in indices:
        path[i]
    # A mutation may fail during an access. Check that action before
    # rejecting the partial trace, so controls exercise the intended error.
    check(target is not None, "incomplete decoder trace")
    return path, target, tuple(values)


def decode(body, fields, args):
    row = trace_input(body, fields, args, probe=True)
    return trace_state(body, decode_bodies.paths([row])[0])


def paths(body, routine, args):
    work = [()]
    while work:
        choices = work.pop()
        reader = execute_bodies.Execution(body.text, True, routine, args, choices)
        check(reader.code == body.code, "different execution syntax")
        path = PathState(body)
        try:
            check(reader.run(path) and len(reader.guards) == len(choices), "incomplete C execution")
        except execute_bodies.Split:
            check(len(choices) < 16, "unexpected branch depth")
            work.extend((choices+(True,), choices+(False,)))
            continue
        yield choices, path


def instructions(bodies, tables, requests):
    sites = Evidence()
    reached = set()
    examples = {}
    inputs = []
    for pc, word, tag, args, result, values in requests:
        actual, _, _, fields = next(r for group in tables.values() for r in group if word & r[1] == r[2])
        check(actual == tag and args == [(word >> p) % (1 << n) for p, n in fields],
              "different decoder inputs")
        inputs.append(trace_input(bodies[tag], fields, args))
        examples.setdefault(tag, (fields, args))
    observations = decode_bodies.paths(inputs)
    for (pc, word, tag, _, result, values), observed in zip(requests, observations, strict=True):
        trace, name, output = trace_state(bodies[tag], observed)
        check(decode_bodies.TARGETS[name] == result and tuple(values) == output,
              "different execution inputs")
        sites.record(trace, (pc, word), execute_bodies.symbol(name))
        reached.add((result, output))
    check(len(requests) == len({r[0] for r in requests}) == 971 and len(reached) == 808,
          "incomplete C decoder inventory")
    return sites, sorted(reached), examples


def executions(routines, reached):
    targets = {i: name for name, i in decode_bodies.TARGETS.items()}
    calls = Evidence()
    observed = {}
    for index, args in reached:
        name = targets[index]
        decisions = []
        for choices, trace in paths(routines[index], name, args):
            calls.record(trace, (args, choices))
            decisions.append(choices)
        observed[(name, args)] = len(decisions)
    check(len(calls.functions) == 35 and calls.counts["paths"] == 1455, "incomplete C branch inventory")
    return calls, observed


def collect(model, bodies, routines, spans=None):
    check(len(bodies) == 62 and len(routines) == 35, "incomplete C modules")
    functions = {}
    for group in (bodies, routines):
        for _, text in group.values():
            name = header(text)[0]
            check(name not in functions, "repeated function")
            functions[name] = text
    targets = {header(text)[0]: header(text)[2] for _, text in routines.values()}
    meta = layout(model, functions, spans)

    def prepare(group):
        return {i: Body(text, *meta[header(text)[0]], targets) for i, (_, text) in group.items()}

    return prepare(bodies), prepare(routines), meta


def check_controls(dec, routines, meta, examples, reached):
    """Change actual statements, after checking the original pinned bytes."""
    passed = []

    def reject(label, body, old, new, reason, run=None):
        check(body.text.count(old) == 1, "ambiguous scratch control "+label)
        try:
            changed = Body(body.text.replace(old, new), *meta[body.name], body.targets)
            if run:
                run(changed)
        except ValueError as exc:
            check(reason in str(exc), f"unexpected {label} failure: {exc}")
            passed.append(label)
            return
        raise ValueError("accepted invalid scratch change "+label)

    d = dec[18]
    def unique(pattern, body):
        found = re.findall(pattern, body.text)
        check(len(found) == 1, "missing or ambiguous mutation site in "+body.name)
        return found[0]

    # Locate the temporaries in this emission. Numbering changes when
    # compiling the complete model with a different version of Sail.
    def field(name):
        return unique(r"CONVERT_OF\(lbits, fbits\)\(&(zghz3\d+), "+name+
                      r", UINT64_C\(5\) , true\);", d)

    rd, rn = field("zRd"), field("zRn")
    index = unique(r"sail_unsigned\(&(zghz3\d+), "+rd+r"\);", d)
    reset = f"RECREATE(sail_int)(&{index});"
    reject("missingReset", d, reset, "", "missing or repeated RECREATE")
    reject("wrongResetType", d, reset, reset.replace("sail_int", "lbits"), "wrong managed types")
    reject("earlyRead", d, f"sail_unsigned(&{index}, {rd})",
           f"sail_unsigned(&{index}, {rn})", "read before definition",
           lambda changed: decode(changed, *examples[18]))

    add = routines[8]
    add_args = next(a for i, a in reached if i == 8)

    def run(changed):
        for _, path in paths(changed, add.name[1:].replace("zz", "z"), add_args):
            path.finish()

    create = unique(r"\bCREATE\(ztuple_z8z5bvzCz0z5bv4z9\)\(&zgsz3\d+\);", add)
    kill = create.replace("CREATE", "KILL")
    reject("missingCreation", add, create, "", "no preceding reset", run)
    reject("doubleCreation", add, create, create+"\n"+create, "duplicate CREATE", run)
    reject("missingKill", add, kill, "", "live local tuple", run)
    reject("doubleKill", add, kill, kill+"\n"+kill, "unmatched tuple KILL", run)
    reject("retiredRead", add, "/* conversions */", kill, "read before definition", run)
    vector = routines[24]
    temp = unique(r"CONVERT_OF\(sail_int, mach_int\)\(&(zghz3\d+), zn\);", vector)
    reject("borrowedWrite", vector, f"(&{temp}, zn)", "(&zelements, zn)", "write to borrowed cell")
    updates = re.findall(r"zElem_set\(&(zghz3\d+), \1, zghz3\d+, (zghz3\d+), (zghz3\d+)\);", vector.text)
    check(len(updates) == 2, "missing vector control locations")
    dest, width, value = updates[0]
    reject("aliasedElement", vector, f"{width}, {value});", f"{width}, {dest});",
           "unsafe overlapping arguments")
    shadow = unique(r"struct zFPCRType zghz3\d+;", routines[6])
    reject("wrongShadow", routines[6], shadow, shadow.replace("zFPCRType","zAccessDescriptor"),
           "incorrect shadow type")
    return passed


def audit(snapshot, bodies, routines, tables, requests, *, controls=False, execution=None):
    """Use pinned inputs from decode_bodies.observe. Optionally compare each branch count."""
    return check_model(hidden_dispatch.model(snapshot), bodies, routines, tables, requests,
                       controls=controls, execution=execution)


def check_model(model, bodies, routines, tables, requests, *, spans=None, controls=False, execution=None):
    """Check bodies against this exact translation unit and its index."""
    dec, ex, meta = collect(model, bodies, routines, spans)
    sites, reached, examples = instructions(dec, tables, requests)
    calls, observed = executions(ex, reached)
    if execution is not None:
        expected = {(name, tuple(args)): n for name, rows in execution.items() for args, n, _ in rows}
        check(expected == observed, "different execution branch coverage")
    cells = Counter(t for slots, _ in meta.values() for t in slots.values())
    check(sites.used.isdisjoint(calls.used), "scratch shared with callee")
    expected_cells = {"I": 1194, "B": 489}
    if nofold_helpers.enabled():
        check(digest(model) == nofold_helpers.MODEL, "wrong scratch control")
        expected_cells = {"I": 1214, "B": 509}
    check(cells == expected_cells, "different managed cell counts")
    check((sites.counts["create"], calls.counts["create"]) == (30, 152), "tuple coverage")
    check(calls.aliases == {"zElem_set": 2360, "add_int": 7, "max_int": 22, "not_bits": 8},
          "different in-place helpers")
    report = {
        "model_sha256": digest(model),
        "static_cells": {"sail_int": cells["I"], "lbits": cells["B"]},
        "unmanaged_struct_shadows": sum(len(s) for _, s in meta.values()),
        "managed_formals": sum(len(b.borrow) for b in ex.values()),
        "distinct_requests": len(reached),
        "checked_branch_counts": execution is not None,
        "decode": sites.report(), "execute": calls.report(),
    }
    if controls:
        report["controls"] = check_controls(dec, ex, meta, examples, reached)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle", type=Path, required=True, help="pinned trajectory.json")
    p.add_argument("--sail", type=Path, required=True)
    p.add_argument("--snapshot", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True, help="new JSON output file")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    base = trajectory.with_handlers(trajectory.checked(
        read_regular(args.bundle, trajectory.MAX_SOURCE, "invalid trajectory bundle")))
    raw, evidence, inputs = decode_bodies.observe(base, args.sail, args.snapshot)
    check(digest(raw) == decode_bodies.SOURCES, "changed body sources")
    check(digest(evidence) == decode_bodies.OBSERVATIONS, "changed execution observations")
    report = audit(args.snapshot, *inputs, controls=args.controls, execution=json.loads(evidence)["execution"])
    report["observations_sha256"] = digest(evidence)
    with args.out.open("xb") as f:
        f.write(trajectory.canonical(report))
    print(f"Checked 97 C functions and {report['execute']['counts']['paths']} execution paths.")
    if args.controls:
        print(f"Rejected {len(report['controls'])} altered cell histories.")


if __name__ == "__main__":
    main()
