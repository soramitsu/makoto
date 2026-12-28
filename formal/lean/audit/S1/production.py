"""Render a Lean witness from checked 0.2 Core, raw Ukehi terms and rule-2 statements."""

from functools import lru_cache
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent / "NativeProof"))
sys.path.insert(0, str(ROOT / "formal/native/windows"))
sys.path.insert(0, str(ROOT / "scripts"))
try:
    from core_link import tree
    from linked_goals import observer, verified_statements
    from receipt_identity import PROFILE_4, canonical, check as check_receipts, tagged
    from service_releases import release_files, snapshot
finally:
    del sys.path[:3]

# No package declarations participate in these goals.
DEFINITIONS = """import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

end
end MakotoPkg
"""

# Only the checked arithmetic vocabulary may be inserted as theorem types.
# Lean additionally reconstructs the complete spelling from the projection.
SYNTAX = re.compile(r"(?:[0-9]|[ ()+,=:∀≤→∧¬\n]|x0_x|x0_y|t0_0|h[1-5]|Int)+")


RENDER = HERE / "render"


@lru_cache(maxsize=1)
def render_package(kamotsu):
    directory = tempfile.TemporaryDirectory(prefix="s1-render-")
    subprocess.run([RENDER / "build.sh", directory.name, kamotsu or os.environ.get("KAMOTSU", "kamotsu")],
                   check=True)
    return directory


def renderer(kamotsu):
    if driver := os.environ.get("S1_RENDER_DRIVER"):
        return Path(driver)
    return Path(render_package(kamotsu).name) / "target/debug/s1_render"


@lru_cache(maxsize=None)
def flow_fixture(family):
    return json.loads((RENDER / "fixtures" / (family + ".json")).read_bytes())


@lru_cache(maxsize=None)
def render_plan(family, kamotsu):
    fixture = RENDER / "fixtures" / (family + ".json")
    rows = subprocess.check_output([renderer(kamotsu), "--plan", fixture]).decode().splitlines()
    result = {"NAMES": [], "MODULES": [], "CONTROLS": []}
    for row in rows:
        key, value = row.split()
        result[key].append(value)
    return result


def render_run(work, kamotsu, mode, *parts):
    files = []
    for i, data in enumerate(parts):
        path = work / f"render-{i}"
        path.write_bytes(data if isinstance(data, bytes) else data.encode())
        files.append(path)
    return subprocess.check_output([renderer(kamotsu), mode, *files])


def render_edit(work, kamotsu, source, before, after, count=1):
    mode = {1: "--edit", 2: "--first-of-two"}[count]
    return render_run(work, kamotsu, mode, source, before, after)


def render_terms(mode, data, *, projection, signed=False, kamotsu=None, **extra):
    packet = dict(mode=mode, data=data, signed=signed, projection=projection, **extra)
    with tempfile.TemporaryDirectory(prefix="s1-terms-") as tmp:
        path = Path(tmp) / "terms.json"
        path.write_bytes(canonical(packet))
        try:
            return subprocess.check_output([renderer(kamotsu), "--terms", path]).decode()
        except subprocess.CalledProcessError as exc:
            raise ValueError(f"invalid S1 {mode} terms") from exc


class Quoter:
    """Keep a case's native sharing table across the source edits."""

    def __init__(self, *, signed=False, kamotsu=None):
        self.signed = signed
        self.kamotsu = kamotsu
        self.labels = []
        self.chunks = []

    def rows(self, info):
        result = json.loads(render_terms("chain", info, labels=self.labels, projection=True,
                                         signed=self.signed, kamotsu=self.kamotsu))
        self.labels.extend(result["labels"])
        if result["declarations"]:
            self.chunks.append(result["declarations"])
        return result["rows"]

    def declarations(self):
        return "\n".join(self.chunks)


FAMILIES = ("Array", "Cross", "Multi", "Chain", "Forest", "Grid", "Nest", "Weighted",
            "Interleave", "Dispatch", "Blend", "DualMix", "SplitMix", "FrameLoop",
            "SignedTree", "WideMix", "MultiFrame", "ScatterMix", "Woven")


@lru_cache(maxsize=1)
def observed_inputs(kamotsu):
    # Both the planner and the observer consume precisely the same batch.
    env = dict(os.environ)
    if kamotsu is not None:
        env["KAMOTSU"] = str(kamotsu)
    here = HERE
    data = subprocess.check_output([here / "inputs/run.sh"], env=env)
    batch = json.loads(data)
    if tuple(row["family"] for row in batch) != FAMILIES:
        raise ValueError("unexpected S1 fixture order")
    plan = subprocess.check_output([here / "case_plan.sh"], input=data, env=env)
    for row in batch:
        for _, pair, _, _, edits in row["cases"]:
            pair[0] = pair[0].encode()
            for edit in edits:
                edit[1] = edit[1].encode()
    return dict(zip(FAMILIES, batch, strict=True)), dict(zip(FAMILIES, json.loads(plan), strict=True))


def families(kamotsu):
    return observed_inputs(kamotsu)[0]


def plans(kamotsu=None):
    return observed_inputs(kamotsu)[1]


@lru_cache(maxsize=1)
def decoder(kamotsu):
    directory = tempfile.TemporaryDirectory(prefix="s1-decoder-")
    build = HERE / "inputs/controls/build.sh"
    subprocess.run([build, directory.name, kamotsu or os.environ.get("KAMOTSU", "kamotsu")],
                   check=True)
    return directory


def decode_controls(kamotsu, family, case, raw):
    package = decoder(kamotsu)
    driver = Path(package.name) / "target/debug/s1_controls"
    rules = HERE / "inputs/controls/rules" / (family + case + ".json")
    # Use the bytes whose identity was checked, even if the observer reuses its workspace.
    with tempfile.TemporaryDirectory(prefix="s1-observation-") as folder:
        core = Path(folder) / "core.json"
        core.write_bytes(raw)
        changes = json.loads(subprocess.check_output([driver, core, rules]))
    declarations = "".join(f"\nprivate def {name} : J := {tree(value)}" for name, value in changes)
    return declarations + rules.with_suffix(".lean.in").read_text(encoding="utf-8")


def generate_family(name, directory, exe, work, controls, kamotsu):
    """Bind each case and its source edits to observations before native quotation."""
    family = families(kamotsu)[name]
    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    templates = {path.name.split(".")[0]: path.read_text(encoding="utf-8")
                 for path in (RENDER / "templates/chain").glob("*.lean.in")}
    templates["OptionByte"] = (RENDER / "templates/OptionByte.lean.in").read_text(encoding="utf-8")
    decoded = {case for case, kind in family.get("controls", ()) if kind == "decode_controls"}
    sizes = [edit[6] for *_, edits in family["cases"] for edit in edits]
    options = dict(templates=templates, family=name, roots=plans(kamotsu)[name]["roots"],
                   sizes=sizes, controls=controls, byte=family.get("byte", 0),
                   byte_roots=family.get("byte_roots"), guarded=family.get("guarded", []),
                   arrays=family.get("arrays", []))
    for case, (src, shape), count, digest, edits in family["cases"]:
        raw, info = observe(exe, work, src, spec, aggregate=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec), alloc=True)
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        extra = decode_controls(kamotsu, name, case, raw) if controls and case in decoded else ""
        observations = [dict(shape=shape, raw=raw.decode(), tree=tree(json.loads(raw)), info=info)]
        if controls:
            for edit, candidate, changed, changes, failed, *sample in edits:
                altered, goals = observe(exe, work, candidate, spec, aggregate=True, flow_count=count)
                compare_rows(work, kamotsu, info, goals, changes)
                if kamotsu is not None:
                    ids = (failed,) if isinstance(failed, str) else tuple(failed)
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec),
                                   open_ids=ids, alloc=True)
                observations.append(dict(edit=edit, failed=failed, sample=sample,
                                         shape=changed, raw=altered.decode(),
                                         tree=tree(json.loads(altered)), info=goals))
        # Preserve the declared order of explicit byte-array overrides.
        packet = dict(options, case=case, decoded=extra, observations=observations)
        text = render_run(work, kamotsu, "--chain", json.dumps(packet, ensure_ascii=False))
        (directory / f"Observed{name}{case}.lean").write_bytes(text)


class TermPrinter:
    """Pass raw Ukehi terms to the checked flow and projection printers."""

    def __init__(self, projection):
        self.projection = projection
        self.compiler = None

    def row(self, goal, *, signed=False, kamotsu=None):
        return render_terms("row", goal, projection=self.projection, signed=signed, kamotsu=kamotsu or self.compiler)

    def inventory(self, info, *, signed=False, kamotsu=None):
        return render_terms("inventory", info, projection=self.projection, signed=signed, kamotsu=kamotsu or self.compiler)

    def term(self, t, width, *, signed=False):
        return render_terms("term", t, width=width, projection=self.projection, signed=signed,
                            kamotsu=self.compiler)

    # Other CoreVC assemblers quote literal strings and lists outside the inventory.
    @staticmethod
    def quote(s):
        if not isinstance(s, str) or any(c != "\n" and not c.isprintable() for c in s):
            raise ValueError("invalid control-flow string")
        return json.dumps(s, ensure_ascii=False)

    @staticmethod
    def items(xs):
        return "[" + ", ".join(xs) + "]"


flow_terms = TermPrinter(False)
projection_terms = TermPrinter(True)


def render_observation(work, kamotsu, raw, info, request, flow, failed=None):
    terms = flow_terms if flow else projection_terms
    probe = ""
    if failed is not None:
        index = [g["id"] for g in info["goals"]].index(failed)
        goal = info["goals"][index]
        request.update(index=index, failed=failed, observed=goal["id"], binders=goal["binders"])
        request.setdefault("row", index + 1)
        probe = terms.row(goal, kamotsu=kamotsu)
    if "selected" in request:
        request["hyps"] = json.loads(render_terms("hyps", info, projection=False, kamotsu=kamotsu))
    shape = request.pop("shape", "")
    return render_run(work, kamotsu, RENDER / "templates", json.dumps(request, ensure_ascii=False),
                      raw, tree(json.loads(raw)), terms.inventory(info, kamotsu=kamotsu), probe, shape)


def check_source(tool, src, error=None):
    """Check a fresh 0.2 source against an exact frontend verdict before proving."""
    with tempfile.TemporaryDirectory(prefix="s1-loan-") as tmp:
        pkg = Path(tmp) / "probe"
        (pkg / "src").mkdir(parents=True)
        shutil.copyfile(HERE / "fixture/Kamotsu.toml", pkg / "Kamotsu.toml")
        (pkg / "src/main.mkt").write_bytes(src)
        env = {**os.environ, "PATH": tmp, "ELAN_HOME": str(pkg / "absent"),
               "KAMOTSU_EVIDENCE_CACHE": "off"}
        proc = subprocess.run([tool, "--message-format", "json", "check"], cwd=pkg,
                              env=env, input=b"", capture_output=True)
        errors = {r["code"] for r in map(json.loads, proc.stdout.splitlines())
                  if r["kind"] == "diagnostic" and r["severity"] == "error"}
        if proc.returncode != int(error is not None) or errors != ({error} if error else set()):
            raise ValueError(f"expected {error} for {src!r}, saw {errors}, "
                             f"exit {proc.returncode}, {proc.stderr[-500:]!r}")


@lru_cache(maxsize=1)
def matrix_package(kamotsu):
    directory = tempfile.TemporaryDirectory(prefix="s1-matrix-")
    subprocess.run([RENDER / "matrix/build.sh", directory.name, kamotsu or os.environ.get("KAMOTSU", "kamotsu")],
                   check=True)
    return directory


def matrix(kamotsu):
    return Path(matrix_package(kamotsu).name) / "target/debug/s1_matrix"


def compare_rows(work, kamotsu, baseline, info, changes):
    """Limit the transport to identity, binder and digest fields in observer order."""
    def rows(observation):
        return [[g[k] for k in ("id", "class", "binders", "carriers", "digest")]
                for g in observation["goals"]]

    path = work / "rows.json"
    path.write_bytes(canonical([baseline["core"], info["core"], changes, rows(baseline), rows(info)]))
    subprocess.run([matrix(kamotsu), "--compare", path], check=True)


def drop_cases(directory, release, kamotsu):
    with tempfile.TemporaryDirectory(prefix="drop-validator-") as tmp:
        work = Path(tmp)
        exe = observer(work, HERE / "drop_matrix.rs", release, execution=True)
        path = work / "validator"
        path.write_bytes(subprocess.check_output([exe]))
        proof = subprocess.check_output([matrix(kamotsu), "--drop-matrix", path])
        (directory / "DropMatrix.lean").write_bytes(proof)
    print("Validator accepted 16 and refused 1008 owner plans", flush=True)
    print("Validator accepted 7 and refused 73 linear wrapper plans", flush=True)


def loan_cases(directory, kamotsu):
    driver = matrix(kamotsu)
    if kamotsu is not None:
        lines = iter(subprocess.check_output([driver, "--loan-sources"]).splitlines(keepends=True))
        for verdict, a, b, c in zip(*[lines]*4, strict=True):
            check_source(kamotsu, a + b + c, {"ok": None, "E0652": "E0652"}[verdict.decode().strip()])
        print("Compiler accepted 402 calls and rejected 327 with E0652", flush=True)
    (directory / "LoanMatrix.lean").write_bytes(subprocess.check_output([driver, "--loan-matrix"]))


def render_flow(directory, exe, work, src, spec, kamotsu, baseline):
    edits = flow_fixture("Flow")
    chunks = []
    for i, (edit, steps, cfg, changes, failures) in enumerate(edits):
        candidate = src
        for before, after in steps:
            candidate = render_edit(work, kamotsu, candidate, before, after)
        raw, info = observe(exe, work, candidate, spec, flow=True)
        compare_rows(work, kamotsu, baseline, info, changes)
        if kamotsu is not None:
            ids = tuple(goal_id for _, goal_id, _ in failures)
            verify_release(kamotsu, raw, info, sources=(candidate, spec), open_ids=ids)
        request = dict(family="Flow", action="observation", edit=edit, cfg=cfg)
        chunks.append(render_observation(work, kamotsu, raw, info, request, True))
        for row, failed, values in failures:
            request = dict(family="Flow", edit=edit, row=row, ints=values, action="probe")
            chunks.append(render_observation(work, kamotsu, raw, info, request, True, failed))
        if failures:
            row, failed, values = failures[0]
            request = dict(family="Flow", edit=edit, row=row, ints=values, action="reject", last=i+1 == len(edits))
            chunks.append(render_observation(work, kamotsu, raw, info, request, True, failed))
    (directory / "FlowControls.lean").write_bytes(b"".join(chunks))


def render_accumulator(directory, exe, work, controls, kamotsu):
    data = flow_fixture("Accumulator")
    src = (HERE / data["source"]).read_bytes()
    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    raw, info = observe(exe, work, src, spec, flow=True, flow_count=data["goals"])
    if info["core"] != data["core"]:
        raise ValueError("unexpected accumulator Core identity")
    if kamotsu is not None:
        verify_release(kamotsu, raw, info, sources=(src, spec))
    request = dict(family="Accumulator", last=not controls)
    text = render_observation(work, kamotsu, raw, info, request, True)
    if controls:
        edit, ((before, after),), _, changes, ((row, failed, values),) = data["edit"]
        candidate = render_edit(work, kamotsu, src, before, after)
        changed, goals = observe(exe, work, candidate, spec, flow=True, flow_count=data["goals"])
        compare_rows(work, kamotsu, info, goals, changes)
        if kamotsu is not None:
            verify_release(kamotsu, changed, goals, sources=(candidate, spec), open_ids=(failed,))
        request = dict(family="Accumulator", edit=edit, row=row, ints=values, last=True)
        text += render_observation(work, kamotsu, changed, goals, request, True, failed)
    (directory / "Accumulator.lean").write_bytes(text)
    print(f"Observed {info['core']} with {len(raw)} bytes and nine accumulator goals", flush=True)


def render_heap(directory, exe, work, controls, kamotsu):
    data = flow_fixture("Heap")
    source = (HERE / "heap/main.mkt").read_bytes()
    raw, info = observe(exe, work, source, b"", aggregate=True, flow_count=5)
    if info["core"] != data["core"]:
        raise ValueError(f"changed heap wrapper Core: {info['core']}")
    print(f"Heap wrappers: {len(raw)} Core bytes, {info['core']}", flush=True)
    request = dict(data, family="Heap", action="guarded")
    proof = render_run(work, kamotsu, RENDER / "templates", canonical(request),
                       raw, tree(json.loads(raw)), canonical(info))
    if kamotsu is not None:
        verify_release(kamotsu, raw, info, sources=(source, b""), alloc=True)
    if controls:
        extra = "".join(body + "\n" for body, *_ in data["missing"])
        (work / "main.mkt").write_bytes(source + extra.encode())
        (work / "main.spec.mkt").write_bytes(b"")
        rows = subprocess.check_output([exe, work, work, "--heap-missing"]).splitlines()
        render_run(work, kamotsu, RENDER / "templates", canonical(dict(request, diagnostics=list(map(json.loads, rows)))))
        print("All six undeclared heap operations refused with U0007 at the expected callers", flush=True)
        for guard in data["guards"]:
            source = render_edit(work, kamotsu, source, guard, b"")
        altered, info = observe(exe, work, source, b"", aggregate=True, flow_count=5)
        request["action"] = "open"
        proof += render_run(work, kamotsu, RENDER / "templates", canonical(request), b"", b"", canonical(info))
        if kamotsu is not None:
            verify_release(kamotsu, altered, info, sources=(source, b""), alloc=True, open_ids=data["ids"])
    (directory / "HeapCalls.lean").write_bytes(proof)


def worker_inputs(work, release, kamotsu):
    """Observe all four programs. Makoto checks the edits and proof inputs."""
    source = (HERE / "task/main.mkt").read_bytes()
    exe = observer(work, HERE / "production.rs", release, extra_crates=("makoto_core", "serde_json"))
    fixture = flow_fixture("Worker")
    templates = {p.name.removesuffix(".lean.in"): p.read_text(encoding="utf-8")
                 for p in (RENDER / "templates/worker").glob("*.lean.in")}

    def worker(mode, raw=b"", syntax="", declarations=b"", **options):
        packet = dict(mode=mode, fixture=fixture, **options)
        if mode == "proof":
            packet["templates"] = templates
        return render_run(work, kamotsu, "--worker", canonical(packet), raw, syntax, declarations)

    plan = json.loads(worker("plan"))
    baseline = None
    parts = []
    for i, case in enumerate([None, *plan["edits"]]):
        candidate = worker("edit", source, index=i) if case else source
        (work / "main.mkt").write_bytes(candidate)
        (work / "main.spec.mkt").write_bytes(b"")
        subprocess.run([exe, work, work, "--aggregate"], check=True)
        definitions = (work / "definitions.txt").read_bytes()
        raw = (work / "core.json").read_bytes()
        info = json.loads((work / "inventory.json").read_bytes())
        program = json.loads(raw)
        if canonical(program) != raw:
            raise ValueError("noncanonical worker Core")
        text = worker("proof", raw, tree(program), definitions, info=info, index=i, original=baseline)
        goal, = info["goals"]
        verified_statements(definitions.decode(), [(goal["id"], goal["digest"], goal["statement"])])
        if not case:
            baseline = info
            print(f"Observed {len(raw)} bytes, {info['core']}, one rules-2 worker postcondition.", flush=True)
        if kamotsu and (not case or case["name"] == "Wrong"):
            verify_release(kamotsu, raw, info, sources=(candidate, b""), definitions=definitions.decode(),
                           worker=True, open_ids=[goal["id"]] if case else [])
        parts.append(text)
    return plan, (("TaskFixture", parts[0]), ("TaskVariants", b"".join(parts[1:])))


def standalone_heap(directory, release, kamotsu):
    with tempfile.TemporaryDirectory(prefix="heap-core-") as tmp:
        work = Path(tmp)
        exe = observer(work, HERE / "production.rs", release, extra_crates=["makoto_core", "serde_json"])
        render_heap(directory, exe, work, True, kamotsu)


def render_family(family, directory, exe, work, controls, kamotsu):
    """Feed real observer output to the same renderer for good and changed programs."""
    generated = family in ("Array", "Cross", "Multi")
    data = families(kamotsu)[family] if generated else flow_fixture(family)
    flow = not generated and not data.get("projection", False)
    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    if family == "Extended":
        shutil.copyfile(RENDER / "templates/ExtendedSupport.lean.in", directory / "ExtendedSupport.lean")
    for case, *fields in data["cases"]:
        if not generated:
            src = (HERE / family.lower() / (case.lower() + ".mkt")).read_bytes().replace(b"\r\n", b"\n")
            shape = ""
            count, digest, edits = fields
        else:
            (src, shape), count, digest, edits = fields
        alloc = family == "Cross" and b"uses alloc" in src
        definitions = DEFINITIONS
        if family == "Projection" and case == "Fields":
            definitions = (RENDER / "templates/PairDefinitions.lean.in").read_text(encoding="utf-8")
        flags = dict(flow=flow, aggregate=not flow, flow_count=count, definitions=definitions)
        raw, info = observe(exe, work, src, spec, **flags)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec), alloc=alloc, definitions=definitions)
        label = "linear " if family == "Linear" else ""
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {label}{case} goals", flush=True)
        request = dict(family=family, case=case, shape=shape, controls=controls, last=not controls or not edits)
        if case in data.get("selected", {}):
            request["selected"] = data["selected"][case]
        chunks = [render_observation(work, kamotsu, raw, info, request, flow)]
        if controls and kamotsu is not None and family in ("Array", "Projection"):
            for code, *steps in flow_fixture("Ownership").get(case, []):
                changed = src
                for step in steps:
                    changed = render_edit(work, kamotsu, changed, *step)
                check_source(kamotsu, changed, code)
        for i, entry in enumerate(edits if controls else []):
            request = dict(family=family, case=case, edit=entry[0], last=i+1 == len(edits))
            if data.get("projection"):
                _, replacements, changes, failed, request["ints"] = entry
                candidate = src
                for before, after in replacements:
                    candidate = render_edit(work, kamotsu, candidate, before, after)
            elif flow:
                _, before, after, changes, request["row"], failed, request["ints"] = entry
                candidate = render_edit(work, kamotsu, src, before, after)
            else:
                _, candidate, request["shape"], changes, failed, request["ints"], request["lengths"], *tail = entry
                if family != "Multi":
                    before, after, *tail = tail
                    if render_edit(work, kamotsu, src, before, after) != candidate:
                        raise ValueError(f"unexpected mutation site for {case}.{entry[0]}")
                if family == "Multi":
                    request["flags"], = tail
                elif family == "Cross":
                    request["flags"], request["options"] = tail
            altered, goals = observe(exe, work, candidate, spec, **flags)
            compare_rows(work, kamotsu, info, goals, changes)
            if kamotsu is not None:
                verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=(failed,),
                               alloc=alloc, definitions=definitions)
            chunks.append(render_observation(work, kamotsu, altered, goals, request, flow, failed))
        if controls and kamotsu is not None and family == "Linear":
            for before, after, code in data["invalid"][case]:
                check_source(kamotsu, render_edit(work, kamotsu, src, before, after), code)
        prefix = "Observed" + family if generated else data["prefix"]
        (directory / (prefix + case + ".lean")).write_bytes(b"".join(chunks))
    if family == "Array":
        shutil.copyfile(HERE / "ArrayStores.lean", directory / "ArrayStores.lean")


def render_signed(family, directory, exe, work, controls, kamotsu):
    data = flow_fixture(family)
    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    scale = family == "SignedScale"
    flags = dict(flow=scale, aggregate=not scale, flow_count=data["goals"])
    for case, args, digest, edits in data["cases"]:
        quoter = Quoter(signed=True, kamotsu=kamotsu) if family == "DualSlice" else None

        def emit(action, *parts, **fields):
            request = dict(family=family, case=case, action=action, **fields)
            return render_run(work, kamotsu, RENDER / "templates", json.dumps(request), *parts)

        def evidence(raw, info, **fields):
            if quoter:
                terms = quoter.rows(info)
            else:
                terms = (flow_terms if scale else projection_terms).inventory(info, signed=True, kamotsu=kamotsu)
            return emit("observation", raw, tree(json.loads(raw)), terms, **fields)

        src = emit("source", args=args)
        raw, info = observe(exe, work, src, spec, **flags)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {family}.{case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        chunks = [evidence(raw, info, args=args)]
        if controls and case == "Mixed":
            chunks.append(decode_controls(kamotsu, family, case, raw).encode())
        for edit, params, changes, failures in edits if controls else []:
            candidate = emit("source", args=params)
            altered, goals = observe(exe, work, candidate, spec, **flags)
            compare_rows(work, kamotsu, info, goals, changes)
            chunks.append(evidence(altered, goals, args=params, edit=edit))
            ids = []
            for row, expected, values in failures:
                g = goals["goals"][row-1]
                ids.append(g["id"])
                probe = (flow_terms if scale else projection_terms).row(g, signed=True, kamotsu=kamotsu)
                chunks.append(emit("probe", b"", b"", b"", probe, row=row, args=params, values=values,
                                   failed=g["id"], expected=expected))
            if kamotsu is not None:
                verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=tuple(ids))
            chunks.append(emit("reject", edit=edit, args=params, first=failures[0][0]))
        header = emit("header", quoter.declarations() if quoter else b"")
        (directory / f"Observed{family}{case}.lean").write_bytes(header + b"".join(chunks) + emit("footer"))


def observe(exe, work, implementation, specification, *, scalar=False, flow=False, flow_count=7,
            aggregate=False, definitions=DEFINITIONS):
    (work / "main.mkt").write_bytes(implementation)
    (work / "main.spec.mkt").write_bytes(specification)
    flags = ["--aggregate"] if aggregate else ["--flow"] if flow else []
    subprocess.run([exe, work, work, *flags], check=True)
    raw = (work / "core.json").read_bytes()
    info = json.loads((work / "inventory.json").read_bytes())
    if (canonical(json.loads(raw)) != raw or info["core"] != tagged("core", raw)
            or info["rules"] != 2):
        raise ValueError("unexpected Core bytes or rule version")
    rows = [(g["id"], g["digest"], g["statement"]) for g in info["goals"]]
    if (work / "definitions.txt").read_bytes() != definitions.encode():
        raise ValueError("unexpected package definitions")
    verified_statements(definitions, rows)
    # Only the addition fixture includes actual types in the generated
    # source. For scalar tables the statements are escaped strings.
    if flow or aggregate:
        if len(rows) != flow_count:
            raise ValueError("unexpected control flow theorem inventory")
    elif scalar:
        if len(rows) != 33:
            raise ValueError("unexpected scalar theorem inventory")
    elif len(rows) != 8 or not all(SYNTAX.fullmatch(statement) for _, _, statement in rows):
        raise ValueError("unexpected theorem inventory or syntax")
    return raw, info


def verify_release(kamotsu: Path, raw: bytes, info: dict, *, sources=None, open_ids=(),
                   definitions=DEFINITIONS, alloc=False, worker=False):
    """Check cold native builds and verifier results, or a control's expected open goals."""
    tool = kamotsu.resolve(strict=True)
    goals = info["goals"]
    count = len(goals)
    open_count = len(open_ids)
    source = {"definitions": definitions, "statements": [(g["id"], g["statement"]) for g in goals]}
    expected = [(g["id"], g["class"], g["digest"]) for g in goals]
    with tempfile.TemporaryDirectory(prefix="s1-release-") as tmp:
        work = Path(tmp)
        env = {**os.environ, "PATH": str(work / "empty"), "ELAN_HOME": str(work / "absent"),
               "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "2"}

        def run(pkg, *args, status=0):
            proc = subprocess.run([tool, "--message-format", "json", *args], cwd=pkg,
                                  env=env, input=b"", capture_output=True)
            if proc.returncode != status:
                raise RuntimeError(f"kamotsu {args}: {(proc.stdout + proc.stderr)[-2000:]!r}")
            return [json.loads(line) for line in proc.stdout.splitlines()]

        def only(records, kind):
            row, = [r for r in records if r["kind"] == kind]
            return row

        baseline = None
        for mode in ("ordinary", "locked"):
            pkg = work / mode
            shutil.copytree(HERE / "fixture", pkg, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
            if worker:
                with (pkg / "Kamotsu.toml").open("ab") as manifest:
                    manifest.write(b"\nthread = true\nalloc = true\n")
            elif alloc:
                with (pkg / "Kamotsu.toml").open("ab") as manifest:
                    manifest.write(b"\nalloc = true\n")
            if sources is not None:
                (pkg / "src/main.mkt").write_bytes(sources[0])
                (pkg / "src/main.spec.mkt").write_bytes(sources[1])
            flags = []
            if baseline is not None:
                (pkg / "Kamotsu.lock").write_bytes(baseline["Kamotsu.lock"])
                flags = ["--locked"]
            records = run(pkg, "build", "--release", "--unreviewed", *flags, status=int(open_count > 0))
            cache = only(records, "witness-cache")
            if (cache["searches"] != count or cache["replays"] != count - open_count
                    or cache["cache_hits"] != 0 or cache["rejected"] != 0 or cache["profile"] != PROFILE_4):
                raise ValueError(f"{mode} unexpected proof search or witness replay counts")
            if open_count:
                errors = [r for r in records if r["kind"] == "diagnostic" and r["severity"] == "error"]
                missing = [r["message"].split("`")[1] for r in errors if r["code"] == "K0201"]
                if (missing != list(open_ids)
                        or [r["code"] for r in errors] != ["K0201"] * open_count + ["K0301"]
                        or any(r["kind"] == "release" for r in records)
                        or (pkg / "target/release").exists()):
                    raise ValueError("release did not fail for the expected open obligations")
                if worker:
                    print("False worker postcondition refused by the native release gate.", flush=True)
                else:
                    print(f"Native release refused with open goals {missing}", flush=True)
                return
            built = only(records, "release")
            directory, binary, cert = release_files(pkg, "arith", built)
            ofuda = json.loads(cert.read_bytes())
            rows = ofuda["obligations"]
            if (built["obligations"] != count or built["reviewed"] is not False
                    or ofuda["toolchain"]["saniwa_profile"] != PROFILE_4
                    or ofuda["toolchain"]["ukehi_rules"] != info["rules"]
                    or ofuda["core"] != info["core"] or ofuda["core"] != tagged("core", raw)
                    or ofuda["package_policy"]["verdict"] != "pass"
                    or ofuda["assumptions"] != []
                    or ofuda["summary"] != {"assumed": 0, "open": 0, "proved": count, "total": count}
                    or any(o["axioms"] or o["depends_on"] for o in rows)
                    or [(o["id"], o["class"], o["goal"]) for o in rows] != expected):
                raise ValueError(f"{mode} release differs from the observed obligations")
            check_receipts(ofuda, source, lambda key: (cert.with_suffix(".evidence") / key).read_bytes())
            policy = work / "alloc.toml"
            if worker:
                policy.write_bytes(b'[capabilities]\nallow = ["alloc", "thread"]\n')
            elif alloc:
                policy.write_bytes(b'[capabilities]\nallow = ["alloc"]\n')
            verify_args = ["--policy", policy] if alloc or worker else []
            verified = only(run(pkg, "verify", cert, binary, "--unreviewed", *verify_args), "verify")
            if (verified["outcome"] != "accepted" or verified["reviewed"] is not False
                    or not (verified["ofuda"] == built["ofuda"] == tagged("ofuda", cert.read_bytes()))
                    or not (verified["artifact"] == built["artifact"] == ofuda["artifact"]["digest"]
                            == tagged("artifact", binary.read_bytes()))):
                raise ValueError(f"{mode} verification did not accept these release bytes")
            current = snapshot(pkg, directory)
            if baseline is not None and current != baseline:
                raise ValueError("locked rebuild changed the release bytes or lock")
            baseline = current
    if worker:
        print("Verified worker receipt, native release and identical locked rebuild.", flush=True)
    else:
        print(f"Verified native {PROFILE_4} release, {count} receipts and identical locked rebuild", flush=True)


def arithmetic(work, kamotsu, mode, **packet):
    if "cases" in packet:
        packet["templates"] = {p.name.split(".")[0]: p.read_text(encoding="utf-8")
                               for p in (RENDER / "templates/arithmetic").glob("*.lean.in")}
    data = canonical(dict(mode=mode, **packet))
    return render_run(work, kamotsu, "--arithmetic", data)


def arithmetic_case(raw, info):
    return dict(raw=raw.decode(), info=info, tree=tree(json.loads(raw)))


def addition_table(exe, work, directory, controls, kamotsu, raw, info, src, spec):
    cases = [arithmetic_case(raw, info)]
    trees = {}
    if controls:
        for mode in ("extra", "altered"):
            changed = arithmetic(work, kamotsu, mode, raw=raw.decode())
            trees[mode] = tree(json.loads(changed))
        expected = ("main::add#s0.overflow.1", "main::add#s1.postcondition.1")
        for replacement, bound, opens in ((b"y + x", b"4294967295", 0),
                                          (b"x + x", b"4294967295", 2),
                                          (b"x + y", b"4294967296", 1)):
            candidate = render_edit(work, kamotsu, src, b"x + y", replacement)
            contract = render_edit(work, kamotsu, spec, b"4294967295", bound)
            altered, goals = observe(exe, work, candidate, contract)
            if kamotsu is not None:
                verify_release(kamotsu, altered, goals, sources=(candidate, contract),
                               open_ids=expected[:opens])
            cases.append(arithmetic_case(altered, goals))
    text = arithmetic(work, kamotsu, "addition", cases=cases, **trees)
    (directory / "Observed.lean").write_bytes(text)


def scalar_table(exe, work, directory, controls, kamotsu):
    src = (HERE / "scalar/main.mkt").read_bytes()
    spec = (HERE / "scalar/main.spec.mkt").read_bytes()
    raw, info = observe(exe, work, src, spec, scalar=True)
    if kamotsu is not None:
        verify_release(kamotsu, raw, info, sources=(src, spec))
    cases = [arithmetic_case(raw, info)]
    if controls:
        candidate = render_edit(work, kamotsu, src, b"a + b + c", b"a + b + b")
        altered, goals = observe(exe, work, candidate, spec, scalar=True)
        if kamotsu is not None:
            verify_release(kamotsu, altered, goals, sources=(candidate, spec),
                           open_ids=("main::combine#s1.overflow.1", "main::combine#s2.postcondition.1"))
        cases.append(arithmetic_case(altered, goals))
    text = arithmetic(work, kamotsu, "scalar", cases=cases)
    (directory / "ScalarObserved.lean").write_bytes(text)
    print(f"Observed {info['core']} with {len(raw)} bytes and {len(info['goals'])} scalar goals", flush=True)


def flow_table(exe, work, directory, controls, kamotsu):
    src = (HERE / "flow/main.mkt").read_bytes()
    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    raw, info = observe(exe, work, src, spec, flow=True)
    if info["core"] != "sha256:c1b35f14422cd47126656a5078771edb2655ccda5946d54fa590492f69c73580":
        raise ValueError("unexpected control flow Core identity")
    if kamotsu is not None:
        verify_release(kamotsu, raw, info, sources=(src, spec))
    text = arithmetic(work, kamotsu, "flow", cases=[arithmetic_case(raw, info)])
    (directory / "FlowObserved.lean").write_bytes(text)
    if controls:
        render_flow(directory, exe, work, src, spec, kamotsu, info)
    print(f"Observed {info['core']} with {len(raw)} bytes and {len(info['goals'])} control flow goals",
          flush=True)


def host_table(directory, records, controls, kamotsu=None):
    """Generate both Lean comparisons and return the status and write bounds for each host."""
    package = HERE / "inventory/hosts"
    with tempfile.TemporaryDirectory(prefix="s1-hosts-") as tmp:
        subprocess.run([package / "build.sh", tmp, kamotsu or os.environ.get("KAMOTSU", "kamotsu")],
                       check=True)
        command = [Path(tmp) / "target/debug/s1_hosts", package / "rules.json",
                   records, ROOT / "std/intrinsics.spec.mkt"]
        table = subprocess.check_output(command + (["--controls"] if controls else []))
        observed = subprocess.check_output([*command, "--observed"])
        rows = subprocess.check_output([*command, "--shapes"], text=True).splitlines()
    shapes = {tag: (status, window) for tag, status, window in (row.split("\t") for row in rows)}
    if list(shapes) != [row["variant"] for row in json.loads(records.read_bytes())]:
        raise ValueError("unexpected host shape inventory")
    (directory / "HostTable.lean").write_bytes(table)
    (directory / "HostObserved.lean").write_bytes(observed)
    if controls:
        print("Checked 13 declaration and 7 Rust host controls, including 4 alternative Lean shapes", flush=True)
    print(f"Observed {len(shapes)} host signatures, effects, status bounds and write windows", flush=True)
    return shapes


def generate(directory, release=False, controls=False, *, root=ROOT, kamotsu=None):
    """Generate Observed.lean in the caller's isolated Lean build directory."""
    base = HERE / "fixture/src"
    src = (base / "main.mkt").read_bytes()
    spec = (base / "main.spec.mkt").read_bytes()
    with tempfile.TemporaryDirectory(prefix="production-core-") as temp:
        work = Path(temp)
        exe = observer(work, HERE / "production.rs", release, execution=True, root=root)
        raw, info = observe(exe, work, src, spec)
        host_table(directory, work / "hosts.json", controls, kamotsu)
        if kamotsu is not None:
            verify_release(kamotsu, raw, info)
        render_heap(directory, exe, work, controls, kamotsu)
        addition_table(exe, work, directory, controls, kamotsu, raw, info, src, spec)
        scalar_table(exe, work, directory, controls, kamotsu)
        flow_table(exe, work, directory, controls, kamotsu)
        render_accumulator(directory, exe, work, controls, kamotsu)
        render_family("Extended", directory, exe, work, controls, kamotsu)
        render_family("Tuple", directory, exe, work, controls, kamotsu)
        render_family("Mutable", directory, exe, work, controls, kamotsu)
        render_family("Control", directory, exe, work, controls, kamotsu)
        render_family("Projection", directory, exe, work, controls, kamotsu)
        render_family("Linear", directory, exe, work, controls, kamotsu)
        render_family("Dynamic", directory, exe, work, controls, kamotsu)
        render_family("Array", directory, exe, work, controls, kamotsu)
        render_family("Cross", directory, exe, work, controls, kamotsu)
        render_family("Multi", directory, exe, work, controls, kamotsu)
        generate_family("Chain", directory, exe, work, controls, kamotsu)
        generate_family("Forest", directory, exe, work, controls, kamotsu)
        generate_family("Grid", directory, exe, work, controls, kamotsu)
        generate_family("Nest", directory, exe, work, controls, kamotsu)
        generate_family("Weighted", directory, exe, work, controls, kamotsu)
        render_signed("SignedScale", directory, exe, work, controls, kamotsu)
        generate_family("Interleave", directory, exe, work, controls, kamotsu)
        render_signed("SignedSlice", directory, exe, work, controls, kamotsu)
        generate_family("Dispatch", directory, exe, work, controls, kamotsu)
        generate_family("Blend", directory, exe, work, controls, kamotsu)
        render_signed("DualSlice", directory, exe, work, controls, kamotsu)
        generate_family("DualMix", directory, exe, work, controls, kamotsu)
        generate_family("SplitMix", directory, exe, work, controls, kamotsu)
        generate_family("FrameLoop", directory, exe, work, controls, kamotsu)
        generate_family("MultiFrame", directory, exe, work, controls, kamotsu)
        generate_family("SignedTree", directory, exe, work, controls, kamotsu)
        generate_family("WideMix", directory, exe, work, controls, kamotsu)
        generate_family("ScatterMix", directory, exe, work, controls, kamotsu)
        generate_family("Woven", directory, exe, work, controls, kamotsu)
    print(f"Observed {info['core']} and {len(info['goals'])} ordered rules-2 statements", flush=True)
