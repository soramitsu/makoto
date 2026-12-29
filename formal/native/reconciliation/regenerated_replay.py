#!/usr/bin/env python3
"""Replay the matched branch observations with the existing retail closure."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import branch_operands as operands, regenerated_tokens as tokens, regenerated_program as program
    from . import translation_flow, emulator_callbacks, translation_context, branch_profile
    from . import branch_guards, translation_registers
else:
    import branch_operands as operands
    import regenerated_tokens as tokens
    import regenerated_program as program
    import translation_flow
    import emulator_callbacks
    import translation_context
    import branch_profile
    import branch_guards
    import translation_registers

check, read, digest, canonical = operands.check, operands.read, operands.digest, operands.canonical
HERE = Path(__file__).resolve().parent
CALLBACK_PROOFS = read(HERE/"recorder_checks/proofs.json",1<<16,"missing callback inventory")
check(digest(CALLBACK_PROOFS)=="85d9654e8b91a189f563ac0172d8c4fa5db14c4d33b8c3f63955e44f18fd6b88",
      "changed callback inventory")
EXTRA = {
    **{k:tuple(v) for k,v in json.loads(CALLBACK_PROOFS).items()},
    "SailReserved": ("checked arguments", "03"),
    "AddressFlow": ("complete erase exit corresponding stable", "01112"),
    "AddressInstances": ("earlierOk snapshotOk currentOk outputOk matched cross boundary distinguish", "00001211"),
    "EmulatorCallbacks": ("normal matched historic", "122"),
    "EmulatorReadback": ("sail generated swapped wrongTarget callbacks cross", "111122"),
    "AddressContext": ("correct visible unchanged", "222"),
    "ContextTables": ("sourceValid targetValid wrongRegime missingPayload paired crossRevision", "001022"),
    **translation_registers.PROOFS,
    "BranchWire": ("inverse exactByte exactStream faithful unique matched arbitrary flags retail", "112333333"),
    "BranchRecorder": ("decoded defaultCase emitted write complete monitored", "011223"),
    "RecorderReadback": ("older newer shift swap missing records", "000003"),
    "BranchSegments": ("single resumed combine reconstruct exactJoin partition determined retail fixed", "333333333"),
    "BranchWrites": ("agree abort normal distinguish", "1121"),
    "BranchReadback": ("decodes correspondence matched cannot_mix", "2222"),
    "BranchProgram": ("accepted", "2"),
    "BranchCode": ("src tgt sourceKind sourceOrder sourceTarget sourceFlag targetKind targetOrder targetTarget targetFlag",
                   "1111111111"),
    "BranchInterpreter": ("agree resolution issueEq simulation", "3333"),
    "BranchProfile": ("permitted guards effects correspondence action_eq agree", "112223"),
    "BranchProfileCode": ("src tgt paired caller cross sourceLast sourceFilter sourceArgs sourceIsb sourceTaken sourcePrevious sourceProbe sourceExit targetLast targetFilter targetArgs targetIsb targetTaken targetPrevious targetProbe targetExit",
                          "112331111111111111111"),
    "BranchProfileGuards": ("field observed disabled writes action_eq agree", "332223"),
    "BranchProfileGateCode": ("src tgt fields boot gate paired caller sourceAccess sourceLimit sourceEnabled sourceLevel targetAccess targetLimit targetEnabled targetLevel",
                              "110122311111111"),
    "BranchProfileBits": ("src tgt runtimeBit helpersAgree primitiveBit pbt wrongTest wrongWidth", "11113311"),
    "BranchObservations": ("oldRead oldCorrect freshRead freshCorrect bound mixed transfer stream cuts allPrefixes interpreted",
                           "12122233333"),
}
GENERATED = ("RetailBoot", "HiddenDispatchData", "RecorderReadback", "AddressInstances", "EmulatorReadback", "ContextTables", "RegisterTables",
             "BranchCode", "BranchProfileCode", "BranchProfileGateCode", "BranchObservations")
ASSUMPTIONS = {"1": "propext", "2": "propext, Quot.sound", "3": "propext, Classical.choice, Quot.sound"}


def conclusion(key, name, level):
    prefix = f"'NiuePay.{key}.{name}'"
    if level == "0":
        return prefix+" does not depend on any axioms"
    return prefix+f" depends on axioms: [{ASSUMPTIONS[level]}]"


def verify(reports):
    expected = set(operands.ORDER) | {"BranchHalt", "BranchPrefixes"} | operands.GENERAL.keys() | EXTRA.keys()
    check(reports.keys() == expected, "wrong branch proof closure")
    operands.verify({key: reports[key] for key in operands.ORDER})
    operands.verify_halt(reports["BranchHalt"])
    operands.verify_prefixes(reports["BranchPrefixes"])
    operands.verify_general({key: reports[key] for key in operands.GENERAL})
    for key, (names, levels) in EXTRA.items():
        lines = [conclusion(key, name, level)
                 for name, level in zip(names.split(), levels, strict=True)]
        check(reports[key].splitlines() == lines, "wrong declaration or assumptions for "+key)
    return sum(len(text.splitlines()) for text in reports.values())


def extension(bundle, deps, record):
    raw = read(bundle/"arm64/operands/branch-operands.json", 1 << 20, "missing operands")
    src = operands.extension(raw, deps)
    for key in ("BranchHalt", "BranchPrefixes", *operands.GENERAL, *EXTRA):
        if key not in GENERATED:
            src[key] = read(HERE/(key+".lean"), 1 << 20, "missing "+key).decode()
    src.update(tokens.protocol(record["protocol"]))
    src["RecorderReadback"] = tokens.recorder_witness(record["recorder"])
    src["EmulatorReadback"] = emulator_callbacks.witness(record["callbacks"])
    src["AddressInstances"] = translation_flow.witness(record["address"])
    src["ContextTables"] = translation_context.witness(record["context"])
    src["BranchCode"] = program.witness(*record["programs"])
    src["BranchProfileCode"] = branch_profile.witness(record["profile_paths"])
    src["BranchProfileGateCode"] = branch_guards.witness(record["profile_guards"])
    src["RegisterTables"] = translation_registers.witness(record["registers"], record["context"])
    src["BranchObservations"] = tokens.witness(
        record["old"], record["fresh"], record["sail"], record["generated"])
    check(not deps.keys() & src.keys(), "shadowed module")
    return src


def checked_proof(bundle, folder, expected):
    """Recreate all generated sources and check a saved conclusion ledger.

    This mode does not run Lean. The default run reconstructs the closure
    from source, calls Lean and leanchecker, and writes the ledger.
    """
    raw = read(folder/"observations.json", 2 << 20, "missing saved observations")
    check(digest(raw) == expected, "different saved observation")
    _, full, memory, helpers, _ = operands.branch_helpers.replay_inputs(bundle)
    deps = full | memory | helpers
    src = extension(bundle, deps, json.loads(raw))
    reports = json.loads(read(folder/"reports.json", 1 << 20, "missing proof ledger"))
    count = verify(reports)
    result = json.loads(read(folder/"summary.json", 1 << 20, "missing summary"))
    check(type(result["trusted"]) is int and result["trusted"] in (0, len(deps)), "unknown cache")
    check(result == summary(deps, src, reports, count, result["trusted"], raw), "unexpected proof binding")
    for key in GENERATED:
        check(read(folder/(key+".lean"), 1 << 20, "missing generated file") == src[key].encode(),
              "changed generated source "+key)
    return result


def summary(deps, src, reports, count, trusted, raw):
    return dict(prior=len(deps), trusted=trusted, extension=len(src), conclusions=count,
                reports_sha256=digest(canonical(reports)), sources={k: digest(v.encode()) for k,v in src.items()},
                observations_sha256=digest(raw))


def replay(args, record):
    lean = args.lean_bin.resolve(strict=True)
    check(subprocess.check_output([lean/"lean", "--version"], text=True).startswith(
        "Lean (version 4.30.0,"), "requires Lean 4.30.0")
    branch = operands.branch_helpers
    base, full, memory, helpers, pinned = branch.replay_inputs(args.bundle)
    deps = full | memory | helpers
    src = extension(args.bundle, deps, record)
    with TemporaryDirectory(prefix="sail-recheck-") as tmp:
        path = Path(tmp).resolve()
        if args.trusted_objects:
            print("Trusting 827 source-matched objects.", flush=True)
            reports = operands.warm(lean, path, src, [(full, args.trusted_objects),
                (memory, args.memory_objects or args.trusted_objects),
                (helpers, args.branch_objects or args.trusted_objects)], extension_order=tuple(EXTRA))
        else:
            bodies = operands.bodies
            entire = bodies.trajectory.kernel.replay(deps | src, path/"lean", lean, args.jobs,
                                                       stack=262144, progress=bodies.trajectory.progress)
            bodies.verify({key: entire[key] for key in full}, base)
            prior = {key: entire[key] for key in helpers}
            branch.verify_extension(prior, {key: entire[key] for key in memory})
            check(prior == pinned["reports"], "different branch reports")
            reports = {key: entire[key] for key in src}
    total = verify(reports)
    result = summary(deps, src, reports, total, len(deps) if args.trusted_objects else 0, canonical(record))
    args.out.mkdir()
    for name, data in [("reports", reports), ("observations", record), ("summary", result)]:
        (args.out/(name+".json")).write_bytes(canonical(data))
    for key in GENERATED:
        (args.out/(key+".lean")).write_text(src[key])
    print("Checked", len(src), "extension modules and", total, "conclusions.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("bundle", "lean-bin", "out"):
        p.add_argument("--"+arg, required=True, type=Path)
    for arg in ("trusted-objects", "memory-objects", "branch-objects"):
        p.add_argument("--"+arg, type=Path)
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 21))
    p.add_argument("--observations", type=Path, required=True)
    args = p.parse_args()
    if args.out.exists():
        p.error("choose a new output directory")
    if (args.memory_objects or args.branch_objects) and not args.trusted_objects:
        p.error("separate caches require --trusted-objects")
    if __package__:
        from . import regenerated_projection as projection
    else:
        import regenerated_projection as projection
    raw = read(args.observations, 2 << 20, "missing observations")
    check(digest(raw) == projection.REPORT, "unexpected observations")
    replay(args, json.loads(raw))


if __name__ == "__main__":
    main()
