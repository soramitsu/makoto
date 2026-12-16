"""Produce or replay source-bound Saniwa A2 evidence for linked Norito entries."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macho import require
from norito import PACKAGE, ROOT, digest, parse_source_verification, sha, snapshot_source


def native_evidence(image, core, ofuda, work, previous=None, *, guards=False, widths=False, loops=False, padding=False, tails=False, spans=False, span_transfer=False, crc_step=False):
    """Use only after the matching capability-free source certificate has passed replay."""
    families = [label for enabled, label in ((guards, "-guards"), (widths, "-widths"), (loops, "-loops"), (padding, "-padding"), (tails, "-tails"), (spans, "-spans"), (span_transfer, "-span-transfer"), (crc_step, "-crc-step")) if enabled]
    require(len(families) <= 1, "choose one Saniwa evidence family")
    mode = ("replay" if previous is not None else "produce") + "".join(families)
    work.mkdir()
    bundle = work / "native.a2.json"
    if previous is not None:
        shutil.copyfile(previous, bundle)
    with tempfile.TemporaryDirectory(dir=work) as base, (work / "saniwa.log").open("wb") as log:
        result = subprocess.run(
            [
                "cargo",
                "run",
                "--release",
                "--locked",
                "-q",
                "-p",
                "saniwa",
                "--example",
                "norito_native",
                "--",
                mode,
                image,
                core,
                ofuda,
                base,
                bundle,
            ],
            cwd=ROOT,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
    if result.returncode:
        raise ValueError((work / "saniwa.log").read_text(errors="replace")[-4000:])
    data = json.loads(bundle.read_bytes())
    return bundle, {
        "image_sha256": data["image_sha256"],
        "core_sha256": data["core_sha256"],
        "source_certificate": data["source_certificate"],
        "entries": sorted(data["evidence"]),
        "bundle_sha256": sha(bundle.read_bytes()),
    }


def run(args):
    with tempfile.TemporaryDirectory(prefix="norito-saniwa-") as directory:
        work = Path(directory)
        image = work / "library.dylib"
        ofuda, core = snapshot_source(work / "source", args.ofuda, args.core)
        shutil.copyfile(args.image, image)
        core.write_bytes(core.read_bytes().removesuffix(b"\n"))
        cert = json.loads(ofuda.read_bytes())
        require(
            cert["package"]["name"] == "norito"
            and cert["package"]["kind"] == "lib"
            and cert["core"] == digest("core", core.read_bytes())
            and cert["summary"]["total"] == cert["summary"]["proved"]
            and not cert["assumptions"]
            and not any(cert["capabilities"].values()),
            "requires the matching proved, capability-free Norito source certificate",
        )
        # Fresh source replay authenticates the claimed source closure and totality.
        subprocess.run(
            [args.kamotsu.resolve(), "--package", args.package.resolve(), "verify", ofuda, core, *args.review_flags],
            cwd=ROOT,
            check=True,
            env=dict(os.environ, KAMOTSU_JOBS=os.getenv("KAMOTSU_JOBS", "10")),
        )
        bundle, result = native_evidence(
            image, core, ofuda, work / "native", args.evidence if args.mode == "replay" else None,
            guards=args.guards, widths=args.widths, loops=args.loops, padding=args.padding, tails=args.tails, spans=args.spans,
            crc_step=args.crc_step,
        )
        if args.mode == "produce":
            args.evidence.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=args.evidence.parent, delete=False) as tmp:
                path = Path(tmp.name)
                try:
                    with bundle.open("rb") as src:
                        shutil.copyfileobj(src, tmp)
                    tmp.close()
                    path.replace(args.evidence)
                finally:
                    path.unlink(missing_ok=True)
        print(f"Accepted {len(result['entries'])} native A2 objects for {result['source_certificate']}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["produce", "replay"])
    for key in ("image", "core", "ofuda", "evidence"):
        p.add_argument("--" + key, type=Path, required=True)
    families = p.add_mutually_exclusive_group()
    families.add_argument("--crc-step", action="store_true", help="check the signed streaming CRC byte update")
    families.add_argument("--spans", action="store_true", help="check the stateful field and byte writer callers")
    families.add_argument("--tails", action="store_true", help="prove linked tail-call arguments and destinations against Core")
    families.add_argument("--padding", action="store_true", help="prove the signed SHA padding helpers")
    families.add_argument("--widths", action="store_true", help="prove full release width and frame alignment entries")
    families.add_argument("--loops", action="store_true", help="prove the inlined release length-counter transitions and termination")
    families.add_argument("--guards", action="store_true", help="check the release epilogue and fatal branch propositions")
    p.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    p.add_argument("--package", type=Path, default=PACKAGE, help="source checkout whose Ofuda is replayed")
    run(parse_source_verification(p))
