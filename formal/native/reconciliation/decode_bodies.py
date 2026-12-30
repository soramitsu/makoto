#!/usr/bin/env python3
"""Check the reached instruction bodies over the pinned retail trajectory.

Replay needs Python 3.10+, Kamotsu, the three source bundles and Lean.
With --sail and --snapshot, regenerate the extension and compare the
normal effect traces of the 35 reached execution routines as well.
The symbolic audit is separate from the kernel replay.
Use --reader-controls to check decoder observations and --primitive-controls
to check the runtime helpers scoped to the no-fold experiment.
"""
import argparse
from contextlib import contextmanager
from contextvars import ContextVar
from functools import lru_cache
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import decode_syntax
else:
    import decode_syntax

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import check, digest, read_regular as read, encoded, run_checker
sys.path.pop(0)

LOCAL = ("BodyPrimitives", "BodyPlan", "BodySites", "BodyTrajectory")
CARRY = ("CarryBody", "CarryBodyProof", "CarryBodySail", "CarryBodyCells", "CarryBodyC",
         "CarryBodyChecked", "CarryBodySites")
SOURCES = "03a122631f4273a3f264a54cc119448675d3a88a915f05695dab22e4e3425be8"
OBSERVATIONS = "e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de"
BASE_SHA256 = "fd821c10dc096e4c4e5191f57aae5c73c6c90a686d7173509657b7f7dd379ee7"
REPORTS = "094171e9e7ce1f40b28a3f862be552dff79ba2c82acd512c26ed69a695fb5f73"
EFFECT_LOCAL = ("EffectLemmas", "EffectLogic", "EffectTrajectory", "ConditionCode",
                "ConditionProof", "ConditionSites", "ConditionTrajectory", "ConditionPrefix", "ConditionCensus",
                "ConditionBranches", "ConditionTransfers", "ConditionCoverage")
EFFECT_SOURCES = "701ab39c8482027a906ba924a10b802cd64479387a1b6b704928a9b05d53648f"
EFFECT_REPORTS = "a4862dbe1e48ec678d023aaffbb58c0e43c061333297707984b28bb502543d85"


# Codes and order are part of BodyPlan.lean, including in authenticated
# bundles whose source comment refers to the original decode_export.ROUTINES.
ROUTINES = json.loads((HERE/"decode_programs/targets.json").read_bytes())
TARGETS = {name: i for i, name in enumerate(ROUTINES, 1)}
check(len(ROUTINES) == len(TARGETS) == 35, "invalid decoder target list")


ENUM = json.loads((HERE/"decode_programs/enums.json").read_bytes())
ENUMS = {name: 128+i for i, name in enumerate(ENUM)}
check(len(ENUM) == len(ENUMS) == 29, "invalid decoder enumeration")


# The execution and decoder observers share one dynamic scope. Only this
# module owns it, including when the driver is invoked as a script.
_NOFOLD = ContextVar("unfolded_arm_emulator", default=None)


def nofold_active():
    return _NOFOLD.get() is not None


def scratch_cells(model):
    state = _NOFOLD.get()
    if state is None:
        return {"I": 1194, "B": 489}
    bound, cells = state
    check(bound == model, "wrong scratch control")
    return cells


def reader_check(mode, *inputs):
    return run_checker("reconciliation/reader_checks", [mode], inputs)


@lru_cache(maxsize=1)
def _references():
    return tuple(s.encode() for s in json.loads(reader_check("references")))


def _helpers(zeros, fp16, implementation, header):
    if __package__:
        from . import regenerated_tokens as tokens
    else:
        import regenerated_tokens as tokens
    for reference, observed in zip(_references()[:2], (zeros, fp16), strict=True):
        tokens.correspond(reference, observed)
    reader_check("runtime", implementation, header)


def _nofold_inputs(packet, model):
    if __package__:
        from . import regenerated_tokens as tokens
    else:
        import regenerated_tokens as tokens
    profile = json.loads(reader_check("nofold", model))
    spans = tokens.index(model)
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        tokens.stage_library(packet/"inputs/releases/sail-0.19.tbz", lib)
        parts = (*(model[spans[k]] for k in profile["helpers"]),
                 (lib/"sail.c").read_bytes(), (lib/"sail.h").read_bytes())
    return profile["cells"], parts


@contextmanager
def nofold_control(packet, model):
    cells, parts = _nofold_inputs(packet, model)
    _helpers(*parts)
    token = _NOFOLD.set((model, cells))
    try:
        yield
    finally:
        _NOFOLD.reset(token)


def canonical(data):
    return encoded(data) + b"\n"


def closure(files, root):
    names = run_checker("reconciliation/dispatch_tables", ["closure", root], [encoded(files)])
    return {name: files[name] for name in json.loads(names)}


def direct_sources(file):
    """Only authenticated trajectory text and local handlers enter body replay."""
    source = run_checker("reconciliation/trajectory_checks", ["bundle", file], ())
    extra = run_checker("reconciliation/carry_audit", ["handlers", HERE], ())
    joined = run_checker("reconciliation/trajectory_checks", ["extend"], [source, extra])
    reachable = run_checker("reconciliation/dispatch_tables", ["closure", "SailDirect"], [joined])
    return json.loads(run_checker("reconciliation/carry_audit", ["closure"],
                                  [joined, reachable, reachable]))


def replay(files, directory, lean_bin, jobs, *, stack=262144, progress=True):
    """Use the same source planner, worker and log reader as trajectory.sh."""
    directory.mkdir()
    data = encoded(files)
    plan = run_checker("reconciliation/kernel_bundle", ["plan"], [data], trailing=[directory])
    (directory/"plan").write_bytes(plan)
    worker = HERE/"kernel_bundle/collect.sh"
    status = subprocess.run(["sh", worker, directory, lean_bin, str(jobs), str(stack),
                             str(len(files) if progress else 0)]).returncode
    check(status == 0, "incomplete kernel replay")
    return json.loads(run_checker("reconciliation/carry_audit", ["reports", directory],
                                  [data, (directory/"complete").read_bytes()]))


def decoder(mode, data):
    return run_checker("reconciliation/decode_programs", [mode], [canonical(data)])


def paths(rows):
    data = [ENUM, int(nofold_active()), rows]
    return json.loads(decoder("paths", data))


def paired(sail, c, fields, args):
    return decode_syntax.parse(sail, False), decode_syntax.parse(c, True), fields, args


def compare_paths(sail, c, fields, args):
    return paths([paired(sail, c, fields, args)])[0]


def compare_decoders(sites, tables, bodies):
    selected = json.loads(decoder("select", [sites, list(tables.values())]))
    pairs = paths([paired(*bodies[tag], fields, args) for _, _, tag, fields, args in selected])
    rows = [[pc, word, tag, args, left, right]
            for (pc, word, tag, _, args), (left, right) in zip(selected, pairs, strict=True)]
    forms, requests = json.loads(decoder("collect", [ROUTINES, list(bodies), rows]))
    return {tag: (n, a, b) for tag, n, a, b in forms}, requests


def program_rows(programs):
    return [(tag, *row) for tag, row in programs.items()]


def render_decoders(programs):
    return json.loads(decoder("render", program_rows(programs)))


def check_bindings(programs, requests):
    decoder("verify", [program_rows(programs), requests])


def formula(run):
    return json.loads(decoder("formula", [ROUTINES, run]))


def lean_term(term):
    return decoder("term", term).decode()


def body_controls(bodies, routines, tables, requests):
    if __package__:
        from . import execute_bodies
    else:
        import execute_bodies
    edits = json.loads((HERE/"decode_programs/edits.json").read_bytes())
    data = [edits, ROUTINES, list(bodies.items()), list(routines.items()),
            list(tables.values()), requests]
    controls = json.loads(decoder("controls", data))
    for label, mode, pair, key, args in controls:
        try:
            if mode == "decoder":
                compare_paths(*pair, key, args)
            else:
                execute_bodies.compare(pair, key, args)
        except ValueError as error:
            reason = str(error).partition("\n")[0] if mode == "decoder" else str(error)
            print(f"Refused {label} ({reason[:100]}).")
        else:
            raise ValueError("accepted edit "+label)
    print(f"Rejected all {len(controls)} reached body mutations.")


def checked(raw):
    check(digest(raw) == SOURCES, "different body sources")
    files = json.loads(raw)
    for key in LOCAL+CARRY:
        source = read(HERE/(key+".lean"), 1 << 20, "missing local source")
        check(files[key].encode() == source, "local body changed "+key)
    return files


def effect_sources():
    return {key: read(HERE/(key+".lean"), 1 << 20, "missing effect source").decode()
            for key in EFFECT_LOCAL}


def with_effects(base, raw):
    check(digest(raw) == EFFECT_SOURCES, "different effect proofs")
    extra = json.loads(raw)
    for key, source in effect_sources().items():
        check(extra[key] == source, "local effect proof changed "+key)
    check(not extra.keys() & base.keys(), "shadowed body proof")
    joined = base | extra
    check(closure(joined, "ConditionCoverage").keys() == joined.keys(),
          "unused effect proof")
    return joined


def assemble(base, raw):
    files = checked(raw)
    check(not files.keys() & base.keys(), "shadowed module")
    joined = base | files
    check(closure(joined, "BodyTrajectory").keys() == joined.keys(),
          "unused source module")
    return joined


def extract(sail, model, spans, cname):
    name = cname[1:].replace("zz", "z")
    matches = re.findall(r"^function "+re.escape(name)+r"\b.*?^}", sail, re.M | re.S)
    check(len(matches) == 1, "missing or duplicated definition "+name)
    a, b = spans[cname.encode()]
    return matches[0], model[a:b].decode()


def read_programs(text, model, spans, calls, sites, tables, report):
    """Run the same symbolic observations on either indexed C emission."""
    if __package__:
        from . import execute_bodies
    else:
        import execute_bodies
    bodies = {tag: extract(text, model, spans, name)
              for name, (_, tag) in calls.items() if str(tag) in report["first_tags"]}
    programs, requests = compare_decoders(sites, tables, bodies)
    check(len(programs) == 62 and len(requests) == 971, "incomplete decode")
    bindings = {i: name for name, i in TARGETS.items()}
    routines = {i: extract(text, model, spans, execute_bodies.symbol(name))
                for i, name in bindings.items()}
    report["guards"] = [sum(len(v[j]) for v in programs.values()) for j in (1, 2)]
    report["definitions"] = {
        category: {str(i): [digest(s.encode()) for s in pair] for i, pair in data.items()}
        for category, data in (("decoder", bodies), ("execution", routines))}
    report["requests"] = requests
    return bodies, routines, programs, requests


def observe(base, sail, snapshot, *, effect_files=None, controls=False):
    if __package__:
        from . import isa_crosscheck, vector_sail
    else:
        import isa_crosscheck, vector_sail
    sites = [(int(a, 16), int(b, 16)) for a, b in re.findall(
        r"\((0x\w+), (0x\w+)\)", base["HiddenRegisters"].split("def sites :", 1)[1])]
    with TemporaryDirectory(prefix="sail-inputs-") as work:
        packet = Path(work)/"sites"
        packet.write_bytes(canonical(sites))
        modules, (tables, calls, _), report = json.loads(subprocess.check_output([
            "sh", HERE/"sail_correspondence.sh", "--inputs", sail, snapshot, packet]))
    # The trajectory rejects Reserved at classification. Inventory also
    # checks every word against its mask before selection.
    del modules["SailReserved"]
    for key, text in modules.items():
        check(base[key] == text, "trajectory uses different table "+key)
    source = read(sail, 3 << 20, "missing Sail source")
    check(digest(source) == isa_crosscheck.SAIL_SHA256, "changed Sail definitions")
    text = source.decode()
    model = vector_sail.model(snapshot)
    spans = vector_sail.boundaries(model)
    bodies, routines, programs, requests = read_programs(text, model, spans, calls, sites, tables, report)
    del model
    carry = subprocess.check_output(["sh", HERE/"carry_body.sh", "--modules",
                                     "--sail", sail, "--snapshot", snapshot])
    files = render_decoders(programs) | json.loads(carry)
    files.update({k: read(HERE/(k+".lean"), 1 << 20, "missing proof").decode() for k in LOCAL})
    reached_effects(report, routines, requests, effect_files)
    if effect_files is not None:
        source, generated = condition_inputs(sail, snapshot)
        effect_files["ConditionObserved"] = condition_observed(source, generated)
        if controls:
            condition_declarations(generated)
    return canonical(files), canonical(report), (bodies, routines, tables, requests)


def condition_spec(name):
    return read(HERE/"condition_programs"/name, 1 << 20, "missing condition specification")


def condition(mode, *inputs):
    return run_checker("reconciliation/condition_programs", [mode], inputs)


def condition_inputs(sail, snapshot):
    if __package__:
        from . import vector_sail
    else:
        import vector_sail
    base = read(sail.with_name("v8_base.sail"), 2 << 20, "bad Sail base")
    check(digest(base) == BASE_SHA256,
          "changed Sail base")
    return json.loads(condition("inputs", base, vector_sail.model(snapshot)))


def condition_steps(generated):
    normalized = condition("c-source", generated.encode()).decode()
    return decode_syntax.parse(normalized, True)[2]


def condition_declarations(generated):
    steps = condition_steps(generated)
    types = condition_spec("locals.json")
    condition("declarations", canonical(steps), types)
    print(f"Rejected {len(json.loads(types))} changed ConditionHolds local types.")


def condition_observed(source, generated):
    edits = condition_spec("edits.json")
    payload = condition("syntax", canonical([source, generated]), edits)
    trees = [decode_syntax.parse(raw, c)[2] for c, raw in json.loads(payload)]
    return condition("observed", canonical(trees), condition_spec("locals.json"), edits).decode()


def effect_check(mode, data, *inputs):
    raw = run_checker("reconciliation/effect_terms", [mode], [canonical(data), *inputs])
    return json.loads(raw)


class EffectObservations:
    """Capture unsimplified solver terms and retain sharing within each path."""

    def __init__(self):
        self.requests = []
        self.paths = []

    def record(self, bits, left, right):
        import z3 as z
        nodes = []
        memo = {}

        def expression(x):
            check(z.is_expr(x), "symbolic argument")
            if x in memo:
                return memo[x]
            children = [expression(v) for v in x.children()]
            decl = x.decl()
            width = x.size() if z.is_bv(x) else 0
            if decl.kind() == z.Z3_OP_UNINTERPRETED:
                op, data = "input", []
            elif z.is_bv_value(x):
                op, data = "lit", x.as_long()
            else:
                op, data = str(decl), x.params() if width else []
            memo[x] = len(nodes)
            nodes.append((x.sort().get_id(), width, op, decl.get_id(), data, children))
            return memo[x]

        def state(side):
            guards = [expression(q) for q in side.guards]
            events = [[name, *[int(x) if isinstance(x, (int, bool)) else [expression(x)] for x in args]]
                      for name, *args in side.events]
            return guards, events

        self.paths.append((bits, nodes, state(left), state(right)))

    def save(self, tag, args):
        self.requests.append((tag, args, self.paths))
        self.paths = []

    def observed(self):
        check(not self.paths, "unfinished effect request")
        return effect_check("observe", self.requests)


def reached_effects(report, routines, requests, effect_files):
    """Interpret the actual source and C pairs, retaining paths and call arguments."""
    if __package__:
        from . import execute_bodies
    else:
        import execute_bodies
    bindings = {i: name for name, i in TARGETS.items()}
    terms = EffectObservations() if effect_files is not None else None
    emit = terms.record if terms is not None else None
    report["execution"] = {}
    effects = Counter()
    distinct = sorted({(i, tuple(args)) for _, _, _, _, i, args in requests})
    for i, name in bindings.items():
        result = []
        for tag, args in distinct:
            if i == tag:
                paths, counts = execute_bodies.compare(routines[i], name, args, emit=emit)
                if effect_files is not None:
                    terms.save(i, args)
                result.append([args, paths, counts])
                effects.update(counts)
        check(result, "execution body was never reached")
        report["execution"][name] = result
    report["paths"] = sum(n for rows in report["execution"].values() for _, n, _ in rows)
    report["unique"] = len(distinct)
    report["calls"] = dict(effects)
    if effect_files is not None:
        observation = terms.observed()
        patterns, used, events, _ = observation
        check(events == effects, "different event inventory")
        check(len(patterns) == 15 and used == 1469, "changed effect differences")
        local = effect_sources()
        template = (HERE/"effect_terms/Pair.lean.in").read_bytes()
        modules = effect_check("modules", observation, local["EffectLogic"].encode(), template)
        effect_files.update(local | modules)


def verify(reports, base):
    run_checker("reconciliation/trajectory_checks", ["verify", "direct"],
                [canonical({name: reports[name] for name in base})])
    effect = {k: v for k, v in reports.items() if k.startswith(("Effect", "Condition"))}
    check(digest(canonical(effect)) == EFFECT_REPORTS, "different effect reports")
    check("'NiuePay.Effects.everyStep' depends on axioms: [propext, Classical.choice, Quot.sound]"
          in effect["EffectTrajectory"].splitlines(), "missing effect conclusion")
    for key, conclusion in (("ConditionBranches", "BranchCalls.sites"),
                            ("ConditionTransfers", "Transfers.everyStep"),
                            ("ConditionPrefix", "Prefix.arbitrary"),
                            ("ConditionCoverage", "Prefix.covered"),
                            ("ConditionCoverage", "Prefix.last")):
        expected = f"'NiuePay.{conclusion}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        check(expected in effect[key].splitlines(), "missing conclusion "+conclusion)
    for name in ("retail", "everyStep"):
        expected = f"'NiuePay.Condition.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        check(expected in effect["ConditionTrajectory"].splitlines(), "missing condition theorem "+name)
    extra = {k: v for k, v in reports.items() if k not in base and k not in effect}
    check(digest(canonical(extra)) == REPORTS, "different body reports")
    for mod, name in (("BodySites", "faithful"), ("BodySites", "verifiedEq"),
                      ("BodyTrajectory", "retail"), ("BodyTrajectory", "everyStep")):
        expected = f"'NiuePay.Body.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        check(expected in extra[mod].splitlines(), "missing theorem "+name)


def primitive_controls():
    """Run the Makoto trials through the ordinary decoder and executor."""
    import os
    if __package__:
        from . import execute_bodies
    else:
        import execute_bodies

    def result(test, *args):
        try:
            return [True, test(*args)]
        except ValueError:
            return [False]

    def primitive(values):
        return compare_paths(*values)[1][2][0]

    def changed(parts):
        outcomes = [result(_helpers, *parts)]
        for i, text in json.loads(reader_check("helper-edits", *parts)):
            edited = list(parts)
            edited[i] = text.encode()
            outcomes.append(result(_helpers, *edited))
        return outcomes

    def wrong_model():
        with nofold_control(None, b"unit main(void) {return UNIT;}"):
            return nofold_active()

    probes, calls, _ = json.loads(reader_check("primitive-plan"))
    default = [nofold_active(), *(result(primitive, row) for row in probes[:2]),
               result(wrong_model), result(_helpers, b"", b"", b"", b"")]
    synthetic = changed(_references())
    live = None
    model = os.environ.get("MAKOTO_NOFOLD_C")
    packet = os.environ.get("MAKOTO_PRIOR")
    if model and packet:
        root = Path(packet)
        code = read(Path(model), 512 << 20, "bad input " + Path(model).name)
        _, parts = _nofold_inputs(root, code)
        results = changed(parts)
        with nofold_control(root, code):
            states = [nofold_active()]
            rows = [result(primitive, p) for p in probes]
            execution = object.__new__(execute_bodies.Execution)
            execution.c = True
            env = {}
            execution.assign = lambda k, value: env.update({k: value})
            answers = [result(execution.call, "undefined_int", tuple(map(tuple, args)))
                       for args in calls]
        states.append(nofold_active())
        try:
            with nofold_control(root, code):
                states.append(nofold_active())
                raise RuntimeError("scope control")
        except RuntimeError:
            states.append(True)
        states.append(nofold_active())
        live = [results, rows, [answers, env], states]
    print(reader_check("primitives", canonical([default, synthetic, live])).decode(), end="")


def reader_controls():
    """Run the native decoder plan through the published reader and optional Lean."""
    import os
    from unittest.mock import patch

    def reject(test, *args):
        try:
            test(*args)
        except ValueError as error:
            return str(error)
        return ""

    fixture = HERE/"reader_checks"/"fixtures"/"inputs.json"
    plan = reader_check("reader-plan", fixture.read_bytes())
    inputs, args, locals_, edits, reserved, term, malformed, negative, markers = json.loads(plan)
    sail, c, fields, example = inputs
    pairs = [compare_paths(sail, c, fields, values) for values in args]
    arguments = [(row[0], row[3]) for pair in pairs for row in pair]
    errors = [reject(condition_declarations, src) for src in locals_]
    errors += [reject(compare_paths, sail, src, fields, values) for src, values in edits]
    errors += [reject(compare_paths, sail, c, fields, reserved), reject(lean_term, term)]
    x, y = map(formula, pairs[1])
    requests = [(8, 0, 69, args[1], 2, [2, 4])]
    binding = {69: (2, [x], [y])}
    check_bindings(binding, requests)
    errors.append(reject(check_bindings, {69: (2, [x], [y, y])}, requests))
    errors.append(reject(check_bindings, {69: (2, [((), 3, x[2]), x], [y])}, requests))
    with patch.object(json, "loads", side_effect=AssertionError("parsed changed input")):
        for src in malformed:
            errors.extend((reject(checked, src.encode()), reject(with_effects, {}, src.encode())))

    file_checks = []
    with TemporaryDirectory() as tmp:
        name = Path(tmp)/"source"
        for kind in ("large", "symlink", "fifo"):
            if kind == "large":
                with name.open("xb") as file:
                    file.truncate((1 << 20)+1)
            elif kind == "symlink":
                name.symlink_to(__file__)
            else:
                os.mkfifo(name)
            file_checks.append(bool(reject(read, name, 1 << 20, "bad file")))
            name.unlink()

    kernel = archive = None
    if os.environ.get("LEAN_BIN"):
        lean = Path(os.environ["LEAN_BIN"]).resolve()
        files = {key: (HERE/(key+".lean")).read_text() for key in
                 ("BodyPrimitives", "SailFields", "EffectLemmas", "EffectLogic", "ConditionCode")}
        files.update(render_decoders(binding))
        files["BodyExample"] = example
        kernel = []
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()/"proof"
            replay(files, root, lean, 2, stack=65536, progress=None)
            for claim in negative:
                (root/"Changed.lean").write_text(
                    "import BodyFunctions\nopen NiuePay.Body\nexample : "+claim+" := by decide +kernel\n")
                proc = subprocess.run([lean/"lean", "-j1", "Changed.lean"], cwd=root,
                                      env=dict(os.environ, LEAN_PATH=str(root)),
                                      text=True, capture_output=True)
                kernel.append((proc.returncode, proc.stdout+proc.stderr))

    if os.environ.get("MAKOTO_TEST_CORRESPONDENCE"):
        folder = Path(os.environ["MAKOTO_TEST_CORRESPONDENCE"])
        raw, effects = ((folder/name).read_bytes() for name in ("bodies.json", "effects.json"))
        base = direct_sources(folder/"trajectory.json")
        joined = with_effects(assemble(base, raw), effects)
        changes = []
        for i, marker in markers:
            source = (raw, effects)[i]
            at = source.index(marker.encode())
            changed = source[:at]+b"Z"+source[at+1:]
            changes.append(reject(with_effects, {}, changed) if i else reject(checked, changed))
        archive = len(joined), changes, reject(assemble, {"BodyPlan": ""}, raw)

    data = canonical([arguments, errors, file_checks, kernel, archive])
    print(reader_check("reader", data).decode(), end="")


def main():
    if sys.argv[1:] == ["--primitive-controls"]:
        # Use the same import as execute_bodies even when run as __main__.
        if __package__:
            from . import decode_bodies as decoder
        else:
            import decode_bodies as decoder
        return decoder.primitive_controls()
    if sys.argv[1:] == ["--reader-controls"]:
        return reader_controls()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle", type=Path, required=True, help="pinned trajectory.json")
    p.add_argument("--bodies", type=Path, required=True, help="body sources, output with --sail")
    p.add_argument("--effects", type=Path, required=True, help="effect sources, output with --sail")
    p.add_argument("--lean-bin", type=Path)
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 21))
    p.add_argument("--sail", type=Path)
    p.add_argument("--snapshot", type=Path)
    p.add_argument("--observations", type=Path, help="write the independent audit with --sail")
    p.add_argument("--controls", action="store_true", help="mutate actual bodies with --sail")
    p.add_argument("--sources-only", action="store_true")
    args = p.parse_args()
    if bool(args.sail) != bool(args.snapshot) or (args.observations or args.controls) and not args.sail:
        p.error("supply --sail and --snapshot together for fresh observations or controls")
    if not args.lean_bin and not args.sources_only:
        p.error("supply --lean-bin for replay")
    base = direct_sources(args.bundle)
    if args.sail:
        generated = {}
        raw, evidence, inputs = observe(base, args.sail, args.snapshot, effect_files=generated,
                                        controls=args.controls)
        effect = canonical(generated)
        check(digest(evidence) == OBSERVATIONS, "changed symbolic execution observations")
        if args.controls:
            body_controls(*inputs)
    else:
        raw = read(args.bodies, 1 << 20, "bad body bundle")
        effect = read(args.effects, 1 << 20, "bad effect bundle")
    files = with_effects(assemble(base, raw), effect)
    if args.sail:
        with args.bodies.open("xb") as f:
            f.write(raw)
        with args.effects.open("xb") as f:
            f.write(effect)
        if args.observations:
            with args.observations.open("xb") as f:
                f.write(evidence)
        print("Reproduced 62 pairs of decoders and compared normal helper traces in 35 pairs of routines.")
    print(f"Authenticated {len(files)} modules including extension {SOURCES}", flush=True)
    if args.sources_only:
        print("Skipped kernel replay (--sources-only).")
        return
    lean = args.lean_bin.resolve(strict=True)
    version = subprocess.check_output([lean/"lean", "--version"], text=True)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with TemporaryDirectory(prefix="retail-bodies-") as temp:
        reports = replay(files, Path(temp).resolve()/"proof", lean, args.jobs)
    verify(reports, base)
    print("Checked the two guarded projections at all 971 sites and all 20,069,979 steps.")


if __name__ == "__main__":
    main()
