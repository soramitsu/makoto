#!/usr/bin/env python3
"""Check the reached instruction bodies over the pinned retail trajectory.

Replay needs Python 3.10+, Kamotsu, the three source bundles and Lean.
With --sail and --snapshot, regenerate the extension and compare the
normal effect traces of the 35 reached execution routines as well.
The symbolic audit is separate from the kernel replay.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import decode_syntax, nofold_helpers, trajectory
else:
    import decode_syntax
    import nofold_helpers
    import trajectory

check, digest = trajectory.check, trajectory.digest
read = trajectory.read_regular
canonical = trajectory.canonical
HERE = Path(__file__).resolve().parent
LOCAL = ("BodyPrimitives", "BodyPlan", "BodySites", "BodyTrajectory")
CARRY = ("CarryBody", "CarryBodyProof", "CarryBodySail", "CarryBodyCells", "CarryBodyC",
         "CarryBodyChecked", "CarryBodySites")
SOURCES = "03a122631f4273a3f264a54cc119448675d3a88a915f05695dab22e4e3425be8"
OBSERVATIONS = "e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de"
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


def decoder(mode, data):
    return trajectory.run_checker("reconciliation/decode_programs", [mode], [canonical(data)])


def paths(rows):
    data = [ENUM, int(nofold_helpers.enabled()), rows]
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
    check(trajectory.closure(joined, "ConditionCoverage").keys() == joined.keys(),
          "unused effect proof")
    return joined


def assemble(base, raw):
    files = checked(raw)
    check(not files.keys() & base.keys(), "shadowed module")
    joined = base | files
    check(trajectory.closure(joined, "BodyTrajectory").keys() == joined.keys(),
          "unused source module")
    return joined


def extract(sail, model, spans, cname):
    name = cname[1:].replace("zz", "z")
    matches = re.findall(r"^function "+re.escape(name)+r"\b.*?^}", sail, re.M | re.S)
    check(len(matches) == 1, "missing or duplicated definition "+name)
    a, b = spans[cname.encode()]
    return matches[0], model[a:b].decode()


def observe(base, sail, snapshot, *, effect_files=None, controls=False):
    if __package__:
        from . import carry_body, execute_bodies, sail_correspondence as sc
    else:
        import carry_body
        import execute_bodies
        import sail_correspondence as sc
    if effect_files is not None:
        if __package__:
            from . import condition_body
        else:
            import condition_body
    modules, _, tables, additional = sc.project(snapshot, sail)
    # The trajectory rejects Reserved at classification. Inventory also
    # checks every word against its mask before selection.
    del modules["SailReserved"]
    for key, text in modules.items():
        check(base[key].encode() == text, "trajectory uses different table "+key)
    source = read(sail, 3 << 20, "missing Sail source")
    check(digest(source) == sc.isa_sail.SHA256, "changed Sail definitions")
    text = source.decode()
    sites = [(int(a, 16), int(b, 16)) for a, b in re.findall(
        r"\((0x\w+), (0x\w+)\)", base["HiddenRegisters"].split("def sites :", 1)[1])]
    report = sc.inventory(tables, additional, sites)
    _, calls, _ = sc.source_tables(text)
    model = sc.hidden_dispatch.model(snapshot)
    spans = sc.vector_hidden.boundaries(model)
    bodies = {tag: extract(text, model, spans, name)
              for name, (_, tag) in calls.items() if str(tag) in report["first_tags"]}
    programs, requests = compare_decoders(sites, tables, bodies)
    check(len(programs) == 62 and len(requests) == 971, "incomplete decode")
    bindings = {i: name for name, i in TARGETS.items()}
    routines = {i: extract(text, model, spans, execute_bodies.symbol(name))
                for i, name in bindings.items()}
    del model
    files = render_decoders(programs) | carry_body.modules(sail, snapshot)
    files.update({k: read(HERE/(k+".lean"), 1 << 20, "missing proof").decode() for k in LOCAL})
    report["guards"] = [sum(len(v[j]) for v in programs.values()) for j in (1, 2)]
    report["definitions"] = {
        category: {str(i): [digest(s.encode()) for s in pair] for i, pair in data.items()}
        for category, data in (("decoder", bodies), ("execution", routines))}
    report["requests"] = requests
    reached_effects(report, routines, requests, effect_files)
    if effect_files is not None:
        source, generated = condition_body.inputs(sail, snapshot)
        effect_files["ConditionObserved"] = condition_body.observed(source, generated)
        if controls:
            condition_body.declaration_controls(generated)
    return canonical(files), canonical(report), (bodies, routines, tables, requests)


def effect_check(mode, data, *inputs):
    raw = trajectory.run_checker("reconciliation/effect_terms", [mode], [canonical(data), *inputs])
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
    trajectory.verify({name: reports[name] for name in base}, handlers=True)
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


def main():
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
    base = trajectory.with_handlers(trajectory.checked(read(args.bundle, trajectory.MAX_SOURCE, "bad bundle")))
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
        reports = trajectory.replay(files, Path(temp).resolve()/"proof", lean, args.jobs)
    verify(reports, base)
    print("Checked the two guarded projections at all 971 sites and all 20,069,979 steps.")


if __name__ == "__main__":
    main()
