"""Replay the linked Text memory calls and UTF-8 progress certificates with Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from crc16 import Offset
from flow import PIN, annotate, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module as compile_dependent, get_report
from release.guards import compile_module
from utf8 import Routine, Scalar, ShiftedRoutine, Simd, check_scalar, run as verify_utf8

PUBLIC = "simdutf8::valid_utf8"
PRIVATE = "simdutf8::utf8_words"
FIRST, LIMIT, HEAD = 0x220, 0x430, 0x370


def proof(mode, observation, *models):
    templates = [HERE / name for name in models]
    templates.append(HERE / "utf8_bounds" / (mode + ".lean.inc"))
    return json.loads(run_checker("release/utf8_bounds", [mode], [encoded(observation)], trailing=templates))


def entry(image, core, name):
    index, = [i for i, fn in enumerate(core["fns"])
              if "::".join(fn["name"][k] for k in ("module", "name")) == name]
    return image.core_entries(core)[index]


def vector_observation(image, base, raw):
    memcpy, = [p for p, sym in linkage(image)[0].items() if sym == "_memcpy"]
    return dict(base=base, code=words(raw), memcpy=memcpy)


def vector_proof(image, base, raw):
    return proof("vector", vector_observation(image, base, raw), "text_imports.lean.inc", "utf8_progress.lean.inc")


def run(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    native = verify_utf8(image, core, release=True)
    source, report = vector_proof(image, *entry(image, core, PUBLIC))
    for name, text in [("Flow", (HERE.parent / "Flow.lean").read_text()), ("Utf8Progress", source)]:
        path = out / (name + ".lean")
        path.write_text(text)
        compile_module(path, out)
    report.update(image_sha256=sha(image.data), source_sha256=sha(source.encode()), body_semantics=native)
    write_json(out / "utf8-progress.json", report)
    return report


def counterexample(base, raw):
    # One instruction mutation to B.NE . in the inner continuation loop. A
    # valid three-byte sequence leaves X12=1 and Z clear at the first backedge.
    relative = 0x40c
    raw = bytearray(raw)
    original = struct.unpack_from("<I", raw, relative)[0]
    require(original == 0x54ffff81, "unexpected continuation branch")
    replacement = original & ~(0x7ffff << 5)
    struct.pack_into("<I", raw, relative, replacement)
    routine = ShiftedRoutine(Routine(base, bytes(raw)), 8)
    data = bytes([0xe1, 0x80, 0x80])
    state = Scalar(routine, {1: Offset("input"), 2: len(data)}, data)
    pc = HEAD - 8
    for cost in range(60):
        if pc + 8 == relative:
            break
        pc = state.step(pc)
    require(pc + 8 == relative and state.x[12] == 1 and state.flags[1] is False,
            "missing concrete loop witness")
    before = state.x.copy(), state.flags
    require(state.step(pc) == pc and (state.x, state.flags) == before, "mutant can escape")
    return dict(pc=base + relative, original=original, replacement=replacement, bytes=data.hex(),
                prefix_instructions=cost, remaining=state.x[2], need=state.x[9], left=state.x[12])


def run_scalar(image, core, out, *, checked_inputs=False):
    """Compare every supplied scalar input module before reusing its compiled form."""
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    base, data = entry(image, core, PUBLIC)
    routine = Routine(base, data)
    scalar = ShiftedRoutine(routine, 8)
    check_scalar(scalar)
    scalar.fixed(0x40c, [0xa9477bfd, 0x910203ff, 0xd65f03c0, 0x52800000,
                         0xa9477bfd, 0x910203ff, 0xd65f03c0])
    routine.fixed(FIRST, [0xb4000082, 0x52800028, 0x52800020, 0x14000051, 0x52800020,
                          0xa9477bfd, 0x910203ff, 0xd65f03c0])
    observation = dict(base=base, code=words(data[FIRST:LIMIT]), mutation=counterexample(base, data))
    code, *rows, source, report = proof("scalar", observation)

    def module(name, content):
        path = out / (name + ".lean")
        if checked_inputs:
            require(path.read_bytes() == content and path.with_suffix(".olean").is_file(),
                    f"missing or stale checked scalar input: {path.name}")
        else:
            path.write_bytes(content)
        return path

    model = module("Utf8ScalarModel", (HERE / "utf8_progress_scalar.lean.inc").read_bytes())
    data_module = module("Utf8ScalarCode", code.encode())
    parts = [module(f"Utf8ScalarRows{i}", row.encode()) for i, row in zip(range(8), rows, strict=True)]
    if not checked_inputs:
        compile_module(model, out)
        compile_module(data_module, out)
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(lambda path: compile_module(path, out), parts))
    path = out / "Utf8ScalarProgress.lean"
    path.write_text(source)
    compile_module(path, out)
    report.update(image_sha256=sha(image.data), proof_sha256=sha(path.read_bytes()),
                  model_sha256=sha(model.read_bytes()),
                  certificate_modules_sha256={p.name: sha(p.read_bytes()) for p in [data_module, *parts]})
    write_json(out / "utf8-scalar-progress.json", report)
    return report


def check_high_bit(image, base, data, start, stop, *, private):
    state = Simd(Routine(base, data), image)
    state.data = [255] * 64
    state.x[1] = 0
    state.run(start, stop)
    if private:
        require(state.reads == [(0, 32), (32, 32)], "unexpected high-bit witness loads")
    require(state.x[8] == ("le32", (("max", (255,) * 16), 0, 0, 0)),
            "concrete 64-byte input does not set the TBNZ condition")


def finish(image, core, out, vector, scalar):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    vector, scalar = Path(vector).resolve(), Path(scalar).resolve()
    checksum = sha(image.data)
    v = json.loads((vector / "utf8-progress.json").read_bytes())
    s = json.loads((scalar / "utf8-scalar-progress.json").read_bytes())
    require(v["image_sha256"] == s["image_sha256"] == checksum, "mixed UTF-8 candidate images")
    base, raw = entry(image, core, PUBLIC)
    wrap, payload = entry(image, core, "payload::valid_utf8")
    check_high_bit(image, base, raw, 0x1e8, 0x204, private=False)
    obs = vector_observation(image, base, raw)
    obs.update(wrapper=wrap, payload=words(payload), vector=v, scalar=s)
    source, report = proof("complete", obs, "utf8_progress_complete.lean.inc")
    path = out / "Utf8Complete.lean"
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, vector, scalar])))
    proc = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", out, "-o", path.with_suffix(".olean"), path],
                          cwd=PIN, env=env, capture_output=True, text=True)
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    (out / "axiom-audit.log").write_text(proc.stdout)
    subprocess.run(["leanchecker", path.stem], cwd=PIN, env=env, check=True)
    report.update(image_sha256=checksum, source_sha256=sha(path.read_bytes()))
    write_json(out / "utf8-complete.json", report)
    return report


def run_complete(image, core, out):
    out = Path(out)
    run(image, core, out / "vector")
    run_scalar(image, core, out / "scalar")
    return finish(image, core, out, out / "vector", out / "scalar")


def run_words(image, core, out, utf8, *, vector=None, scalar=None):
    out, utf8 = Path(out).resolve(), Path(utf8).resolve()
    out.mkdir(parents=True, exist_ok=True)
    checksum = sha(image.data)
    previous = get_report(utf8, "utf8-complete.json", checksum)
    vector = (vector or utf8 / "vector").resolve()
    scalar = (scalar or utf8 / "scalar").resolve()
    deps = [out, vector, scalar]
    ref, public = entry(image, core, PUBLIC)
    require(ref == previous["start"], "wrong public validator in scan proof")
    native = verify_utf8(image, core, release=True)
    expected, _ = vector_proof(image, ref, public)
    require((vector / "Utf8Progress.lean").read_bytes() == expected.encode(),
            "vector decoder or public control certificate differs from its linked code")
    model = HERE / "utf8_progress_scalar.lean.inc"
    require((scalar / "Utf8ScalarModel.lean").read_bytes() == model.read_bytes(),
            "scalar semantics differs from the checked public decoder")
    base, data = entry(image, core, PRIVATE)
    obs = vector_observation(image, base, data)
    setup, *chunks, source, report = proof("words", obs)
    load, = [i for i, w in enumerate(obs["code"]) if w == 0xad400420]
    check_high_bit(image, base, data, load * 4, report["mutation"]["pc"] - base, private=True)
    compile_dependent(out, "WordsModel", (HERE / "utf8_words.lean.inc").read_text(), deps)
    compile_dependent(out, "WordsImage", setup, deps)

    def check(pair):
        i, text = pair
        compile_dependent(out, f"WordsTailRows{i}", text, deps)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(check, zip(range(4), chunks, strict=True)))
    digest = compile_dependent(out, "WordsComplete", source, deps)
    report.update(image_sha256=checksum, machine_sha256=sha(data),
                  reachable_semantics_words=native[PRIVATE], proof_sha256=digest)
    write_json(out / "utf8-words-progress.json", report)
    return report


def run_imports(image, core, out):
    """Replay Text memory calls and the fallback exclusions in both validators."""
    from text_copy import run as copy_proofs
    from text_object import run as object_proofs

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    imports, probes = linkage(image)
    names = ("text::empty", "text::assign", "text::copy", PUBLIC, PRIVATE,
             "simdutf8::utf8_block", "payload::valid_utf8")
    routines = []
    for name in names:
        base, body = entry(image, core, name)
        code = words(body)
        depths = []
        if name in (PUBLIC, PRIVATE):
            depths, _ = annotate(base, code, set(image.starts), imports, probes)
        routines.append([base, code, depths])
    observed = dict(routines=routines, starts=list(image.starts),
                    imports=list(imports.items()), probes=sorted(probes))
    models = [HERE / "text_imports.lean.inc"]
    models.extend(HERE / "text_calls" / (key + ".lean.inc")
                  for key in ("constructor", "dispatch", "setup", "changed", "tail", "roots", "marshal"))
    packet = run_checker("release/text_calls", [], [encoded(observed)], trailing=models)
    header, source = packet.split(b"\n", 1)
    report = json.loads(header)

    # Retain the separate Core, copy and SIMD interpreters. Each one
    # checks its local postconditions on the linked instructions.
    copies = out / "copy"
    copies.mkdir(exist_ok=True)
    copy_result = copy_proofs(image, core, copies)
    obj = object_proofs(image, core, out / "object", release=True)
    validators = verify_utf8(image, core, release=True)
    candidate = out / "TextImportCandidate.lean"
    candidate.write_bytes(source)
    env = dict(os.environ, LEAN_PATH=str(out))
    for file in (HERE.parent / "Flow.lean", candidate):
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", file.parent,
                        "-o", out / (file.stem + ".olean"), file], env=env, cwd=PIN, check=True)
    subprocess.run(["leanchecker", "TextImportCandidate"], env=env, cwd=PIN, check=True)
    report.update(image_sha256=sha(image.data), core_structural_sha256=sha(encoded(core)),
                  proof_sha256=sha(candidate.read_bytes()),
                  scoped_text={**obj, **validators, "text::copy": copy_result},
                  hypotheses=["valid disjoint Makoto loans, nonwrapping native object and private stack ranges",
                              "initialized input slice and Darwin ABI preserving callee-saved registers; "
                              "libSystem memcpy/memmove memory contracts"])
    write_json(out / "text-imports.json", report)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=("vector", "scalar", "complete", "words", "imports"), default="vector")
    for key in ("image", "core", "out"):
        p.add_argument("--" + key, type=Path, required=True)
    for key in ("utf8", "vector", "scalar"):
        p.add_argument("--" + key, type=Path)
    a = p.parse_args()
    if a.mode == "words" and not a.utf8:
        p.error("--mode words requires --utf8")
    if a.mode != "words" and any((a.utf8, a.vector, a.scalar)):
        p.error("--utf8, --vector and --scalar apply only to --mode words")
    linked = Image(a.image)
    core = json.loads(a.core.read_bytes())
    if a.mode == "imports":
        report = run_imports(linked, core, a.out)
        print(f'Checked {len(report["memory_sites"])} memory and {len(report["internal_sites"])} internal transfer sites')
    elif a.mode == "words":
        report = run_words(linked, core, a.out, a.utf8, vector=a.vector, scalar=a.scalar)
        keys = ("image_sha256", "name", "start", "machine_sha256", "words", "reachable_semantics_words",
                "scalar_states", "vector_rows", "scalar_maximum", "linear_bound", "domain", "mutation", "proof_sha256")
        print({key: report[key] for key in keys})
    elif a.mode == "complete":
        print(run_complete(linked, core, a.out)["main_instruction_bound"])
    elif a.mode == "scalar":
        report = run_scalar(linked, core, a.out)
        print(f"Checked {report['checked_states']} states with at most {report['scalar_linear']['maximum']} nonempty-tail instructions")
    else:
        print(run(linked, core, a.out)["checked_control_points"], "UTF control points")
