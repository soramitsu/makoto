"""Check release-mode Norito lowering, source-bound native evidence and the linked CRC64 helper."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from core_verify import KERNEL
from crc64_contract import check as checksum_contract
from crc_span import check as crc64_wrapper
from crc64_machine import check as check_crc64
from flow import run as check_flow
from macho import Image, require
from norito import NATIVE_FLAGS, PACKAGE, ROOT, build, command, sha, snapshot_source, write_json
from saniwa.verify import native_evidence

SCALAR = KERNEL | {
    "sha2::rotate_right",
    "sha512::rotate_right",
    "simdutf8::utf8_block",
    "encoder::start",
    "frame::payload_start",
    "frame::extend_crc",
    "payload::read_bool",
    "payload::length_size",
    "payload::varint_width",
    "payload::prefix_width",
}


def build_release(work, compiler, ofuda, artifact, candidate):
    # Both modes use the same signed Core and retained Core-to-native entry table.
    core, meta = build(work, compiler, ofuda, artifact)
    generated = command([compiler, "emit-c", "--release", PACKAGE], stdout=subprocess.PIPE).stdout
    (work / "library.c").write_bytes(generated)
    command(["cc", *NATIVE_FLAGS, "all.c", "-o", "library.dylib"], cwd=work)
    image = Image(work / "library.dylib")
    if candidate is not None:
        require(candidate.read_bytes() == image.data, "release image differs from reproduced candidate")
    meta.update(
        lowering="release",
        generated_c_sha256=sha(generated),
        image_sha256=sha(image.data),
        entries=len(image.core_entries(core)),
        functions=len(image.starts),
    )
    write_json(work / "build.json", meta)
    return core, meta


def run(args, stage):
    certfile, artifact = snapshot_source(stage / "source", args.ofuda, args.artifact)
    core, meta = build_release(stage / "build", args.compiler, certfile, artifact, args.image)
    imagefile = stage / "build/library.dylib"
    corefile = stage / "build/library.core.json"
    with (stage / "source-replay.log").open("wb") as log:
        command(
            [args.kamotsu, "--package", PACKAGE, "verify", certfile, artifact],
            cwd=ROOT,
            stdout=log,
            stderr=subprocess.STDOUT,
            env=dict(os.environ, KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "10")),
        )
    certificate = json.loads(certfile.read_bytes())
    require(
        not any(certificate["capabilities"].values()), "release Unit proofs require a capability-free source"
    )
    with ThreadPoolExecutor(max_workers=2) as pool:
        flow_future = pool.submit(check_flow, imagefile, stage / "flow")
        a2_future = pool.submit(
            native_evidence, imagefile, artifact, certfile, stage / "saniwa", args.replay_native_a2
        )
        with (stage / "scalar.log").open("wb") as log:
            command(
                [
                    sys.executable,
                    HERE / "core_verify.py",
                    "--core",
                    corefile,
                    "--object",
                    imagefile,
                    "--output",
                    stage / "scalar",
                    *(["--replay", args.replay_scalar] if args.replay_scalar else []),
                    *[v for name in sorted(SCALAR) for v in ("--only", name)],
                ],
                cwd=ROOT,
                stdout=log,
                stderr=subprocess.STDOUT,
            )
        scalar = json.loads((stage / "scalar/core-results.json").read_bytes())
        helper = check_crc64(imagefile, "_mk_crc64_xz_copy", True)
        wrapper = crc64_wrapper(Image(imagefile), core, helper, stage / "crc64-wrapper")
        contract = checksum_contract(PACKAGE)
        require(contract["ofuda_definitions"] == certificate["definitions"], "wrong CRC64 Core definitions")
        flow, (_, a2) = flow_future.result(), a2_future.result()
    require(
        all(check["image_sha256"] == meta["image_sha256"] for check in [flow, scalar, helper, a2]),
        "release proofs refer to different images",
    )
    require(
        a2["source_certificate"] == meta["source_certificate"]
        and a2["core_sha256"] == sha(artifact.read_bytes())
        and scalar["core_sha256"] == sha(corefile.read_bytes()),
        "release source identities differ",
    )
    require({row["name"] for row in scalar["entries"]} == SCALAR, "incomplete release scalar checks")
    native_returns = set(a2["entries"]) | SCALAR | {wrapper["name"]}
    native_returns.remove("_norito_generated_main")
    names = {f["name"]["module"] + "::" + f["name"]["name"] for f in core["fns"] if f["intrinsic"] is None}
    require(native_returns <= names, "unknown release function")
    write_json(stage / "flow.json", flow)
    return {
        "build": meta,
        "source_obligations": certificate["summary"],
        "native_a2": a2,
        "normal_return_entries": sorted(native_returns),
        "remaining_core_entries": sorted(names - native_returns),
        "crc64_helper": helper,
        "crc64_wrapper": wrapper,
        "crc64_core": contract,
        "control_and_stack": {
            "routines": len(flow["routines"]),
            "checked_instructions": sum(r["reachable"] for r in flow["routines"]),
            "max_internal_stack_bytes": max(r["max_internal_stack_bytes"] for r in flow["routines"]),
            "max_nested_internal_calls": max(r["max_nested_internal_calls"] for r in flow["routines"]),
            "imports": sorted(flow["imports"].values()),
        },
        "whole_package_functional_refinement": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--image", type=Path, help="require this presented release image to reproduce byte for byte"
    )
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--compiler", type=Path, default=ROOT / "target/release/makotoc")
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    parser.add_argument("--ofuda", type=Path, default=PACKAGE / "target/release/norito.ofuda")
    parser.add_argument("--artifact", type=Path, default=PACKAGE / "target/release/norito")
    parser.add_argument("--replay-scalar", type=Path, help="previous release-mode scalar proof manifest")
    parser.add_argument("--replay-native-a2", type=Path, help="previous release-mode native A2 bundle")
    args = parser.parse_args()
    for key, v in vars(args).copy().items():
        if isinstance(v, Path):
            setattr(args, key, v.resolve())
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out, prefix=".checking-") as tmp:
        stage = Path(tmp) / "proofs"
        stage.mkdir()
        report = run(args, stage)
        complete = Path(tempfile.mkdtemp(dir=args.out, prefix="proofs-"))
        report["proof_directory"] = complete.name
        write_json(stage / "release.json", report)
        stage.replace(complete)
        write_json(args.out / "release.json", report)
    print(f"Accepted release normal-return proofs for {len(report['normal_return_entries'])} Core entries")
