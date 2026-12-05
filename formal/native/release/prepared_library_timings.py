"""Match the proved compact encoder to its timed shared library and recount the raw pairs."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from macho import require
from norito import ROOT, digest, sha, write_json
from release.string_results import archived

sys.path.insert(0, str(ROOT / "examples/norito/benchmark"))
from fixed_prevalidated import summarize


def check(proof_file, timing_file):
    proof, native = archived(proof_file)
    timed = json.loads(timing_file.read_bytes())
    run_name = timed["directory"]
    require(Path(run_name).name == run_name and run_name.startswith("run-"), "invalid timing generation")
    run = timing_file.parent / run_name
    require((run / timing_file.name).read_bytes() == timing_file.read_bytes(), "timing receipts differ")
    binary = (native / "libnorito_onecall.dylib").read_bytes()
    require(binary == (run / "adapter/libnorito_qualified.dylib").read_bytes(), "proof and timing images differ")
    image_hash = sha(binary)
    parts = proof["machine"]
    require({parts[k]["image_sha256"] for k in ("preflight", "crc64", "crc64_progress", "complete_frame", "completion")}
            == {image_hash} and timed["adapter_image_sha256"] == proof["image_sha256"] == image_hash,
            "native proof or timing identifies another library")
    require(parts["complete_frame"]["partitions"].keys() == parts["completion"]["partitions"].keys()
            and len(parts["complete_frame"]["partitions"]) == 10, "incomplete encoder proof")

    program = (native / "consumer/benchmark.core.json").read_bytes()
    reference = (run / "reference.json").read_bytes()
    rust = json.loads(reference)
    public = (run / "three-call.build.json").read_bytes()
    public_build = json.loads(public)
    require(program == (run / "adapter/benchmark.core.json").read_bytes() and
            digest("core", program.removesuffix(b"\n")) == proof["encoder"]["benchmark_core"] == timed["benchmark_core"]
            == rust["benchmark_program"]["benchmark_core"], "emitted consumer Core mismatch")
    require(timed["compiler_sha256"] == proof["compiler_sha256"] and timed["public_signed_source"]
            == proof["source_ofuda"] == public_build["source_certificate"] and
            sha(public) == timed["public_build_sha256"] and
            sha((run / "three-call.dylib").read_bytes()) == public_build["image_sha256"] == timed["public_image_sha256"]
            and digest("core", (native / "source/norito.core").read_bytes()) == public_build["canonical_core"]
            == proof["encoder"]["library_core"] == rust["benchmark_program"]["library_core"], "signed build mismatch")
    require(sha(reference) == timed["reference_receipt_sha256"] and rust["rust_reference"] == timed["rust_reference"]
            and sha((run / "fixed-prevalidated").read_bytes()) == timed["benchmark_sha256"], "timing driver mismatch")

    clocks = {}
    for route, directory in (("one_call", "one-call"), ("three_call", "three-call")):
        expected = timed[route]
        paths = [run / directory / f"process-{i}.csv" for i in range(expected["processes"])]
        require(paths and expected["pairs_per_process"] > 0 and set(paths) == set((run / directory).glob("*.csv")),
                "unexpected timing sample files")
        actual = summarize(paths, expected["pairs_per_process"])
        require(actual == expected, "raw samples differ from timing receipt")
        clocks[route] = actual["clocks"]

    return dict(image_sha256=image_hash, public_image_sha256=timed["public_image_sha256"],
                core=timed["benchmark_core"], source_ofuda=proof["source_ofuda"], rust=timed["rust_reference"],
                partitions=len(parts["complete_frame"]["partitions"]), measurements=clocks,
                native_receipt_sha256=sha(proof_file.read_bytes()), timing_receipt_sha256=sha(timing_file.read_bytes()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("proof", "timings", "out"):
        parser.add_argument("--" + k, required=True, type=Path)
    args = parser.parse_args()
    result = check(args.proof, args.timings)
    write_json(args.out, result)
    print(result["image_sha256"])
