"""Bind release encoder proofs and paired Rust measurements to one linked image."""
import argparse
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from benchmark_result import check as timings
from crc64_machine import check as crc64
from macho import require
from norito import sha, write_json
from prepared import run as preflight
from prepared_frame import run as frame
from release import benchmark_core
from release.prevalidated import ReleaseFrame
from release.crc64_progress import run as crc_progress


def machine_contracts(binary, corefile, stage, replay=None):
    """Prove the encoder's effects and termination on the bytes of one linked image."""
    prefix = preflight(binary, corefile, stage / "preflight", release=True)
    paths = {}

    def finished(name, state):
        rejected = name in {"bad-alignment", "short-or-oversize"}
        # Success traces start at function entry. Rejection traces start
        # after the separately verified, finite preflight decision.
        extra = prefix["max_steps_to_partition"][name] if rejected else 0
        require(state.caller_instructions > 0, "empty encoder trace")
        require(state.crc_calls == (0 if rejected else (2 if state.nonempty else 1)),
                "unexpected number of checksum calls")
        require(state.zero_calls == int(not rejected and state.padded), "unexpected padding call count")
        paths[name] = {"caller_instructions_at_most": state.caller_instructions + extra,
                       "crc_calls": state.crc_calls, "darwin_bzero_calls": state.zero_calls}

    report = {
        "core_json_sha256": sha(corefile.read_bytes()),
        "preflight": prefix,
        "crc64": crc64(binary, "_mk_crc64_update", True),
        "crc64_progress": crc_progress(binary, None, stage / "crc-progress"),
        "complete_frame": frame(binary, stage / "frame", replay, path_type=ReleaseFrame, on_verified=finished),
    }
    digest = sha(binary.read_bytes())
    require(all(report[k]["image_sha256"] == digest for k in
                ("preflight", "crc64", "crc64_progress", "complete_frame")),
            "machine proofs refer to different binaries")
    require(paths.keys() == report["complete_frame"]["partitions"].keys(), "incomplete encoder progress")
    report["completion"] = {
        "image_sha256": digest, "partitions": paths,
        "property": "every admitted execution reaches RET; counts include the caller and exclude callee instructions",
        "domain": "valid disjoint ABI loans, modeled ARM64 execution and a returning Darwin bzero",
        "checksum_termination_proof": report["crc64_progress"]["obligation_sha256"],
    }
    return report


def run(image, core, log, out, replay, sweep="standard", short_log=None, program_core=None, *, record_all=False):
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out, prefix=".checking-") as tmp:
        stage = Path(tmp) / "proofs"
        stage.mkdir()
        binary, corefile, logfile = stage / "string-benchmark", stage / "library.core.json", stage / "string.log"
        for src, dest in ((image,binary),(core,corefile),(log,logfile)):
            shutil.copyfile(src, dest)
        standard = timings(binary, logfile, sweep, require_all_faster=not record_all)
        short = None
        if short_log is not None:
            require(sweep == "standard", "a supplemental short sweep needs the standard sweep as its primary log")
            archived_short = stage / "short.log"
            shutil.copyfile(short_log, archived_short)
            short = timings(binary, archived_short, "short", require_all_faster=not record_all)
        report = machine_contracts(binary, corefile, stage, replay)
        require(report["preflight"]["image_sha256"] == standard["image_sha256"],
                "timings and proofs refer to different binaries")
        report["timings"] = standard
        if short is not None:
            report["short_timings"] = short
        if program_core is not None:
            program = stage / "benchmark.core.json"
            shutil.copyfile(program_core, program)
            logs = [logfile, stage / "short.log"] if short_log is not None else [logfile]
            built = [path for path in logs if "Core sha256:" in path.read_text()]
            require(built, "the original benchmark build log is required for the emitted Core")
            report["benchmark_program"] = [benchmark_core.check(binary, corefile, program, path) for path in built]
        final = Path(tempfile.mkdtemp(dir=out, prefix="proofs-"))
        report["proof_directory"] = final.name
        write_json(stage / "benchmark.json", report)
        stage.replace(final)
        write_json(out / "benchmark.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image","core","log","out"):
        parser.add_argument("--"+name, required=True, type=Path)
    parser.add_argument("--replay-frame", type=Path)
    parser.add_argument("--sweep", choices=("standard", "short"), default="standard")
    parser.add_argument("--short-log", type=Path, help="also qualify short-string timings from this executable")
    parser.add_argument("--benchmark-core", type=Path, help="bind the original benchmark program to the proof")
    parser.add_argument("--record-all", action="store_true", help="retain measured ties and losses in the speed report")
    args = parser.parse_args()
    run(args.image,args.core,args.log,args.out.resolve(),args.replay_frame,args.sweep,args.short_log,args.benchmark_core,record_all=args.record_all)
