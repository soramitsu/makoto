"""Run the compiled structural controls' C edits through the whole-map proof pipeline."""

import os
import re
import shutil
import subprocess

import parallel_dispatch
from parallel_guards import changed, lift as lift_guard


CALLBACK_EDITS = {
    "short_tail": ("i < count; ++i", "count - i > 1; ++i"),
    # A seven-word stride rereads a stored word when the map runs in place.
    "short_stride": ("count - i >= 8; i += 8", "count - i >= 8; i += 7"),
    "wrong_base": ("uint64_t *dst = (uint64_t *)out + first;", "uint64_t *dst = (uint64_t *)out;"),
}
GUARD_EDIT = ("d - s0 : s0 - d) < count * sizeof(uint64_t)", "d - s0 : s0 - d) < count")
WORKER_EDIT = ("quotient + (chunk < remainder)", "quotient - (chunk < remainder)")


def reject_proof(root, mode, env, lean, checker, source_unit, mutant, proof_unit, theorem, diagnostic):
    """Replay the lifted source, then require the proof's first error inside the named theorem."""
    local = root / "audit"
    local.mkdir(parents=True)
    source_path = local / f"{source_unit}.lean"
    source_path.write_text(mutant)
    # Lean resolves the audit namespace from its first root. Supply just the
    # positive proof's unchanged imports there, omitting its production source.
    imports = ["ParallelChunkWords"]
    if proof_unit == "ParallelDispatch":
        imports.append("ParallelMap")
    for name in imports:
        filename = f"{name}.olean"
        (local / filename).symlink_to((mode / "audit" / filename).resolve(strict=True))
    proof_path = local / f"{proof_unit}.lean"
    shutil.copyfile(mode / "audit" / proof_path.name, proof_path)
    env = {**env, "LEAN_PATH": os.pathsep.join((str(root), env["LEAN_PATH"]))}
    source = source_path.relative_to(root)
    subprocess.run([lean, "-DwarningAsError=true", "-o", source.with_suffix(".olean"), source],
                   cwd=root, env=env, check=True)
    subprocess.run([checker, f"audit.{source_unit}"], cwd=root, env=env, check=True)
    proof = proof_path.relative_to(root)
    code, log = parallel_dispatch.output([lean, "-DwarningAsError=true", proof], cwd=root, env=env)
    (root / "diagnostic.log").write_text(log)
    lines = proof_path.read_text().splitlines()
    start, = [i for i, line in enumerate(lines, 1) if line.startswith(f"theorem {theorem} ")]
    end = next(i for i in range(start + 1, len(lines) + 1) if not lines[i - 1])
    first = re.search(rf"^{re.escape(str(proof))}:(\d+):\d+: error: (.*)", log, re.M)
    if (code != 1 or not first or not start <= int(first[1]) < end
            or not first[2].startswith(diagnostic)):
        raise RuntimeError(f"expected {proof_unit}.{theorem} to reject its lifted mutation:\n{log}")
    return f"{theorem} ({proof}:{first[1]})"


def check_pipeline_controls(mode, runtime_shift, lean, checker, env, extract_map, blocks, emitted_dispatcher):
    dispatcher = parallel_dispatch.SOURCE.read_text()
    emitter = parallel_dispatch.EMITTER.read_text()
    for arity in (1, 2):
        folder = mode / f"inputs{arity}"
        original = [(folder / emission).read_text() for emission in ("ordinary.c", "release.c")]

        def mutate(edit):
            return [changed(code, *edit) for code in original]

        def read(pair, expected_dispatcher):
            body, wrapper = extract_map(*pair, arity, runtime_shift, expected_dispatcher)
            blocks(body, arity, runtime_shift)
            return wrapper

        wrapper = read(original, dispatcher)
        slice_edit = ("(*v0).len <= (*v1).len", "(*v0).len < (*v1).len")
        loops = "unexpected callback loops, counters or capture"
        slices = "expected every live slice to share the checked count, base and callback slot"
        for label, edit, reason in (
                ("tail", CALLBACK_EDITS["short_tail"], loops),
                ("stride", CALLBACK_EDITS["short_stride"], loops),
                ("base", CALLBACK_EDITS["wrong_base"], slices),
                ("caller slice bound", slice_edit, slices),
                ("dispatcher identity", WORKER_EDIT, "expected the complete audited dispatcher in both compiler outputs")):
            pair = mutate(edit)
            try:
                read(pair, dispatcher)
            except ValueError as error:
                if str(error) != reason:
                    raise
            else:
                raise ValueError(f"extractor accepted the {label} mutation")

        namespace = "scalar" if arity == 1 else "paired"
        guard = read(mutate(GUARD_EDIT), dispatcher)
        guard_unit = "ParallelGuardSource"
        production = (mode / "audit" / f"{guard_unit}.lean").read_text()
        old, new = (lift_guard(w, arity, namespace) for w in (wrapper, guard))
        if old == new:
            raise ValueError("guard extractor lost the element-count mutation")
        root = folder / "pipeline-controls"
        guard_failure = reject_proof(root / "guard", mode, env, lean, checker, guard_unit,
                                     changed(production, old, new), "ParallelGuards",
                                     f"{namespace}_independent", "Application type mismatch:")

        # A source change can appear consistently in the checkout and both emissions.
        # Pass the changed checkout text in memory and lift the actual emitted dispatcher.
        pair = mutate(WORKER_EDIT)
        read(pair, changed(dispatcher, *WORKER_EDIT))
        dispatchers = {emitted_dispatcher(code) for code in pair}
        if len(dispatchers) != 1:
            raise ValueError("worker control produced different ordinary and release dispatchers")
        dispatch_unit = "ParallelDispatchSource"
        worker = parallel_dispatch.extract(dispatchers.pop(), emitter)
        if worker == (mode / "audit" / f"{dispatch_unit}.lean").read_text():
            raise ValueError("dispatcher extractor lost the worker remainder mutation")
        range_failure = reject_proof(root / "worker", mode, env, lean, checker, dispatch_unit, worker,
                                     "ParallelDispatch", "worker_matches", "Tactic `rfl` failed:")
        print(f"{mode.name} shift, {arity} input stream(s). The extractor rejected changes to the tail, "
              f"stride, base, caller slice bound and dispatcher identity. The lifted guard and worker "
              f"changes failed at {guard_failure} and {range_failure}.", flush=True)
