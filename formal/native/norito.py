"""Build and verify the linked arm64 image of the signed Norito library."""

import argparse
import os
import platform
import sys
from collections import Counter
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from macho import Image, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKAGE = ROOT / "libraries/norito"
NATIVE_FLAGS = [
    "-std=c11",
    "-arch",
    "arm64",
    "-O3",
    "-fwrapv",
    "-fno-strict-aliasing",
    "-fno-builtin",
    "-D_FORTIFY_SOURCE=0",
    "-dynamiclib",
    "-Wl,-no_fixup_chains",
    "-Wl,-no_adhoc_codesign",
    "-install_name",
    "@rpath/norito",
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(kind, data):
    return "sha256:" + sha(b"makoto." + kind.encode() + b".v1\0" + data)


def command(args, **kw):
    return subprocess.run(args, check=True, **kw)


def parse_source_verification(parser, subparser=None):
    """Forward operator trust inputs to a fresh Kamotsu replay when supplied."""
    options = subparser or parser
    options.add_argument("--policy", type=Path, help="trusted verifier policy for Kamotsu source replay")
    options.add_argument("--reviews", type=Path, help="directory of detached specification reviews")
    args = parser.parse_args()
    policy = getattr(args, "policy", None)
    reviews = getattr(args, "reviews", None)
    if (policy is None) != (reviews is None):
        parser.error("supply --policy and --reviews together")
    args.review_flags = ()
    if policy is not None:
        if getattr(args, "source_replay", None) or getattr(args, "index_replays", None):
            parser.error("--policy and --reviews require fresh Kamotsu verification")
        # Some wrappers run Kamotsu from the checkout instead of the caller's cwd.
        args.review_flags = ("--policy", policy.resolve(), "--reviews", reviews.resolve())
    return args


def write_json(path, value):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as temp:
        name = Path(temp.name)
        try:
            json.dump(value, temp, indent=2, sort_keys=True)
            temp.write("\n")
            temp.close()
            name.replace(path)
        finally:
            name.unlink(missing_ok=True)


def snapshot_source(folder, ofuda, artifact):
    """Keep the exact certificate, canonical Core and its source proof objects together."""
    folder.mkdir()
    local_cert, local_core = folder / "norito.ofuda", folder / "norito.core"
    shutil.copyfile(ofuda, local_cert)
    shutil.copyfile(artifact, local_core)
    shutil.copytree(ofuda.with_suffix(".evidence"), folder / "norito.evidence", symlinks=True)
    return local_cert, local_core


def source_obligations(compiler, package, certificate):
    """Bind the emitting compiler's propositions and source definitions to the Ofuda."""
    output = command([compiler, "--message-format", "json", "obligations", package],
                     stdout=subprocess.PIPE).stdout
    records = [json.loads(line) for line in output.splitlines()]
    fields = ("id", "class", "span", "depends_on", "goal")

    def statements(rows):
        return [{key: row[key] for key in fields} for row in rows]

    emitted = statements(row for row in records if row["kind"] == "obligation")
    signed = statements(certificate["obligations"])
    require(emitted == signed and len({r["id"] for r in emitted}) == len(signed),
            "native emitter's ordered source obligations differ from the Ofuda")
    definitions = certificate["definitions"]
    # This CLI version reports the definitions digest and ledger in its Ukehi status.
    summary = f"generated {len(signed)} obligations (definitions {definitions}); ledger: 0 entries"
    require(any(r.get("kind") == "status" and r.get("component") == "Ukehi" and
                r.get("message") == summary for r in records),
            "native emitter's definitions or assumption ledger differ from the Ofuda")
    return {"count": len(signed), "definitions": definitions,
            "ordered_statements_sha256": sha(json.dumps(emitted, separators=(",", ":"), sort_keys=True).encode())}


def link_library(folder, source, output):
    """Produce a loadable ARM64 image without moving the proof-bound sections."""
    # The short provisional ID reserves the original code layout while ld emits
    # its deterministic LC_UUID. Finalize the install ID in reserved header space
    # before signing. The signature authenticates the final load commands.
    command(["cc", *NATIVE_FLAGS, source, "-o", output], cwd=folder)
    command(["install_name_tool", "-id", "@rpath/library.dylib", output], cwd=folder)
    command(["codesign", "--sign", "-", "--identifier", output, "--timestamp=none", output], cwd=folder)
    command(["codesign", "--verify", "--strict", output], cwd=folder)
    if sys.platform == "darwin" and platform.machine() == "arm64":
        # A fresh dyld namespace also checks a second build at the same path.
        probe = ("import ctypes,sys; image=ctypes.CDLL(sys.argv[1]); "
                 "ctypes.c_void_p.in_dll(image,'makoto_core_entries')")
        command([sys.executable, "-c", probe, str((folder/output).resolve())], cwd=folder)


def build(folder, compiler, ofuda, artifact, *, package=PACKAGE, release=False):
    folder.mkdir(parents=True, exist_ok=True)
    cert_bytes = ofuda.read_bytes()
    cert = json.loads(cert_bytes)
    core_bytes = command([compiler, "emit-core", package], stdout=subprocess.PIPE).stdout
    canonical = artifact.read_bytes()
    require(
        cert["package"]["name"] == "norito"
        and cert["package"]["kind"] == "lib"
        and cert["stage"] == "S0"
        and cert["assumptions"] == []
        and cert["summary"]["open"] == 0
        and cert["summary"]["assumed"] == 0
        and cert["summary"]["proved"] == cert["summary"]["total"],
        "expected a fully proved Norito source certificate",
    )
    require(
        core_bytes == canonical + b"\n"
        and digest("core", canonical) == cert["core"]
        and digest("artifact", canonical) == cert["artifact"]["digest"],
        "generated Core differs from the source certificate or library artifact",
    )
    source_goals = source_obligations(compiler, package, cert)
    core = json.loads(canonical)
    (folder / "library.core.json").write_bytes(core_bytes)
    mode = ["--release"] if release else []
    generated = command([compiler, "emit-c", *mode, package], stdout=subprocess.PIPE).stdout
    (folder / "library.c").write_bytes(generated)
    # Give every generated function a stable address at the ABI boundary while
    # allowing ordinary optimization and inlining within its body.
    table = "".join(
        " (void (*)(void))mk_fn%d,\n" % i if f["intrinsic"] is None else " 0,\n"
        for i, f in enumerate(core["fns"])
    )
    (folder / "all.c").write_text(
        '#define main norito_generated_main\n#include "library.c"\n#undef main\n'
        '__attribute__((used,visibility("default"))) void (*const makoto_core_entries[])(void) = {\n'
        + table
        + "};\n"
    )
    link_library(folder, "all.c", "library.dylib")
    image = Image(folder / "library.dylib")
    entries = image.core_entries(core)
    meta = {
        "source_certificate": digest("ofuda", cert_bytes),
        "canonical_core": cert["core"],
        "emitter_source_obligations": source_goals,
        "toolchain": cert["toolchain"]["build"],
        "compiler_sha256": sha(compiler.read_bytes()),
        "generated_c_sha256": sha(generated),
        "image_sha256": sha(image.data),
        "entries": len(entries),
        "functions": len(image.starts),
        "c_flags": NATIVE_FLAGS,
        "install_name": "@rpath/library.dylib",
        "codesign_identifier": "library.dylib",
    }
    write_json(folder / "build.json", meta)
    return core, meta


def summarize(core, image, results, source, flow, blocks, benchmark):
    entries = image.core_entries(core)
    from coverage_audit import proof_inventory

    evidence, calls = proof_inventory(image, core, results)
    require(flow["image_sha256"] == sha(image.data), "control-flow report is for a different image")
    rows = []
    for i, (pc, code) in entries.items():
        fn = core["fns"][i]
        name = fn["name"]["module"] + "::" + fn["name"]["name"]
        checked = evidence[name]
        rows.append(
            {
                "id": i,
                "name": name,
                "public": fn["public"],
                "test": fn["test"],
                "address": pc,
                "bytes": len(code),
                "machine_sha256": sha(code),
                "normal_return": checked or None,
                "linked_core_callees": calls[name],
                "unchecked_linked_core_callees": [n for n in calls[name] if not evidence[n]],
                "status": "checked on stated domain" if checked else "open",
            }
        )
    counts = dict(Counter(row["status"] for row in rows))
    return {
        "source_certificate": source["source_certificate"],
        "core": source["canonical_core"],
        "image_sha256": sha(image.data),
        "states": counts,
        "core_entries": rows,
        "control_and_stack": {
            "routines": len(flow["routines"]),
            "reachable_words": sum(r["reachable"] for r in flow["routines"]),
            "counts": flow["counts"],
            "max_internal_stack_bytes": max(r["max_internal_stack_bytes"] for r in flow["routines"]),
            "max_nested_internal_calls": max(r["max_nested_internal_calls"] for r in flow["routines"]),
        },
        "crc64_instruction_ranges": blocks,
        "benchmark_machine_proofs": benchmark,
        "whole_package_functional_refinement": False,
        "open_properties": [
            "compose all entry domains with actual call-site states and observable progress or source faults",
            "Saniwa replay of a native witness bound to the shipped artifact and its Ofuda",
        ],
    }


def verify(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="norito-machine-") as scratch:
        work = Path(scratch)
        # Every checker below reads a private immutable copy of the presented image.
        imagefile = work / "candidate.dylib"
        shutil.copyfile(args.image, imagefile)
        args = argparse.Namespace(**vars(args))
        args.ofuda, args.artifact = snapshot_source(work / "source", args.ofuda, args.artifact)
        core, source = build(work / "rebuild", args.compiler, args.ofuda, args.artifact)
        image = Image(imagefile)
        require(
            image.data == (work / "rebuild/library.dylib").read_bytes(), "linked image differs from rebuild"
        )
        with (work / "source-replay.log").open("wb") as log:
            command(
                [args.kamotsu, "--package", PACKAGE, "verify", args.ofuda, args.artifact, *args.review_flags],
                stdout=log,
                stderr=subprocess.STDOUT,
                env=dict(os.environ, KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "10")),
            )
        from native_suite import run

        report = run(args, work, out, imagefile, image, core, source)
    print(json.dumps(report["states"]), out / "coverage.json")
    if args.require_entries:
        require(
            all(row["normal_return"] for row in report["core_entries"]),
            "missing native entry proofs; see coverage.json",
        )
    if args.require_complete:
        require(
            report["whole_package_functional_refinement"],
            "native functional refinement is incomplete; see coverage.json",
        )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="action", required=True)
    b = sub.add_parser("build", help="produce the linked checked library and its inventory")
    v = sub.add_parser("verify", help="verify a presented linked library and report coverage")
    for p in (b, v):
        p.add_argument("--out", type=Path, required=True)
        p.add_argument("--compiler", type=Path, default=ROOT / "target/release/makotoc")
        p.add_argument("--ofuda", type=Path, default=PACKAGE / "target/release/norito.ofuda")
        p.add_argument("--artifact", type=Path, default=PACKAGE / "target/release/norito")
    v.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    v.add_argument("--image", type=Path, required=True)
    v.add_argument(
        "--benchmark-image",
        type=Path,
        help="also verify instructions in the exact timed encoder and CRC64 helper",
    )
    v.add_argument(
        "--benchmark-log",
        type=Path,
        help="require faster Makoto medians on both clocks for the full prevalidated sweep",
    )
    v.add_argument(
        "--replay-core",
        type=Path,
        help="reuse archived LRATs after checking regenerated Core/native obligations",
    )
    v.add_argument(
        "--replay-frame",
        type=Path,
        help="reuse archived LRATs after checking regenerated timed frame obligations",
    )
    v.add_argument("--replay-native-a2", type=Path, help="replay previously produced Saniwa native evidence")
    v.add_argument(
        "--require-entries",
        action="store_true",
        help="require a normal-return proof for every concrete Core entry",
    )
    v.add_argument(
        "--require-complete", action="store_true", help="require whole-package functional refinement"
    )
    args = parse_source_verification(cli, v)
    if getattr(args, "benchmark_log", None) and not args.benchmark_image:
        cli.error("--benchmark-log requires --benchmark-image")
    for key in (
        "compiler",
        "kamotsu",
        "ofuda",
        "artifact",
        "replay_core",
        "replay_frame",
        "replay_native_a2",
        "benchmark_log",
    ):
        if getattr(args, key, None) is not None:
            setattr(args, key, getattr(args, key).resolve(strict=True))
    if args.action == "build":
        _, info = build(args.out.resolve(), args.compiler, args.ofuda, args.artifact)
        print(json.dumps(info, indent=2))
    else:
        verify(args)


if __name__ == "__main__":
    main()
