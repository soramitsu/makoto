"""Build and verify the linked arm64 image of the signed Norito library."""

import argparse
import os
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from core_binding import core_check, encoded, run_checker
from macho import Image, inventory_packet, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKAGE = ROOT / "libraries/norito"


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


def archived(report_file):
    """Use the native receipt reader for the archive leaf and check the retained copy."""
    raw = report_file.read_bytes()
    leaf = run_checker("release/string_evidence", ["directory"], [raw]).decode()
    directory = report_file.resolve().parent / leaf
    report = json.loads(raw)
    require(json.loads((directory / report_file.name).read_bytes()) == report, "different archived receipt")
    return report, directory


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
    return json.loads(run_checker("linked_library", ["obligations"], [encoded(certificate), output]))


def signed_clauses(core, mode, fid=None):
    trailing = [] if fid is None else [str(fid)]
    return run_checker("release/signed", [mode], [encoded(core)], trailing=trailing).decode()


def bind_source(image, checked_bytes, canonical, ofuda, replay):
    """Send the original bytes to the source and image readers, and normalized Core to the transfer check."""
    identity = core_check("source", checked_bytes, canonical, ofuda, replay)
    transfer = core_check("compare", json.loads(checked_bytes), json.loads(canonical))
    linked = run_checker("image", ["linked"], [image.data, checked_bytes, image.data, canonical])
    return json.loads(run_checker("release/revision", ["binding"], [identity, linked, transfer]))


def compare_loader(reference, candidate, receipt, digest, out):
    """Run the native loader comparison and Darwin's isolated load probe."""
    command([HERE / "release/loadable_image.sh", "--reference", reference, "--candidate", candidate,
             "--reference-receipt", receipt, "--reference-receipt-sha256", digest,
             "--out", out], stdout=subprocess.DEVNULL)
    return json.loads(Path(out).read_bytes())


def link_library(folder, source, output):
    """Link the signed ABI probe with the same flags as the full library."""
    with tempfile.TemporaryDirectory(prefix="library-probe-") as scratch:
        command(["sh", HERE / "linked_library/link.sh", source, output,
                 HERE / "linked_library/flags.txt", scratch], cwd=folder)


def build(folder, compiler, ofuda, artifact, *, package=PACKAGE, release=False, candidate=None):
    from core_binding import checker_path

    args = ["sh", HERE / "linked_library.sh", "--out", folder, "--compiler", compiler,
            "--ofuda", ofuda, "--artifact", artifact, "--package", package]
    if release:
        args.append("--release")
    if candidate is not None:
        args.extend(["--image", candidate])
    env = dict(os.environ, MAKOTO_IMAGE_READER=str(checker_path("image")),
               MAKOTO_LINKED_LIBRARY=str(checker_path("linked_library")))
    report = command(args, env=env, stdout=subprocess.PIPE)
    return json.loads((folder / "library.core.json").read_bytes()), json.loads(report.stdout)


def summarize(core, image, results, source, flow, blocks, benchmark, *,
              artifact=None, adapter=None, portable=None, faults=None, obligations=None):
    """Build coverage and the open call frontier from the linked image."""
    details = {
        "flags": [[fn["public"], fn["test"]] for fn in core["fns"]],
        "source": source,
        "flow": flow,
        "blocks": blocks,
        "benchmark": benchmark,
    }
    packet = inventory_packet(image, core, results)
    if artifact is None:
        return json.loads(run_checker("inventory", ["coverage"], [packet, image.data, encoded(details)]))
    details.update(
        symbols=image.text_symbols(),
        fn_names=[fn["name"]["name"] for fn in core["fns"]],
        adapter=adapter, portable=portable, faults=faults, obligations=obligations,
    )
    return json.loads(run_checker("inventory", ["suite"], [packet, image.data, encoded(details), artifact]))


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
            report["all_core_entries_checked"],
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
