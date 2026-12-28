"""Build and verify a dynamically loadable Norito compact String encoder on Darwin ARM64."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from macho import Image, require
from norito import ROOT, command, digest, parse_source_verification, sha, snapshot_source, source_obligations, write_json

sys.path.insert(0, str(ROOT / "examples/norito/benchmark"))
from typed import build_adapter


def qualify(stage, package, compiler, kamotsu, ofuda, core, expected, review_flags=()):
    cert, artifact = snapshot_source(stage / "source", ofuda, core)
    source = json.loads(cert.read_bytes())
    canonical = artifact.read_bytes()
    with (stage / "source-replay.jsonl").open("wb") as log:
        command([kamotsu, "--message-format", "json", "--package", package, "verify", cert, artifact, *review_flags],
                stdout=log)
    messages = [json.loads(line) for line in (stage / "source-replay.jsonl").read_bytes().splitlines()]
    verified, = (m for m in messages if m["kind"] == "verify")
    count = len(source["obligations"])
    require(verified["outcome"] == "accepted" and verified["ofuda"] == digest("ofuda", cert.read_bytes())
            and verified["artifact"] == digest("artifact", canonical) and source["core"] == digest("core", canonical)
            and source["package"]["name"] == "norito" and source["stage"] == "S0" and source["assumptions"] == []
            and count and source["summary"] == dict(total=count, proved=count, assumed=0, open=0),
            "the source certificate must prove every obligation of this Norito artifact")
    emitted = command([compiler, "emit-core", package], stdout=subprocess.PIPE).stdout
    require(emitted == canonical + b"\n", "the selected package emits different Core")
    library_core = stage / "library.core.json"
    library_core.write_bytes(emitted)
    source_goals = source_obligations(compiler, package, source)

    consumer = stage / "consumer"
    consumer.mkdir()
    build_log = consumer / "compiler.log"
    with build_log.open("w") as log:
        build_adapter(consumer, compiler, release=True, norito=package, compiler_log=log)
    program = consumer / "benchmark.core.json"
    log = build_log.read_text()
    program_id = digest("core", program.read_bytes().removesuffix(b"\n"))
    require(set(re.findall(r"Core (sha256:[a-f0-9]{64})\)", log)) == {program_id},
            "compiler log does not identify the emitted program")
    goals = re.findall(r"proof replay accepted all (\d+) obligations \(makoto-linear/3\)", log)
    require(len(goals) == 2 and goals[0] == goals[1] and int(goals[0]) > 0,
            "both Core and release C emission must verify the consumer")

    binary = stage / "libnorito_onecall.dylib"
    command(["cc", "-dynamiclib", "-Wl,-no_fixup_chains", "-Wl,-install_name,@rpath/" + binary.name,
             "-o", binary, consumer / "bridge.o"])
    if expected is not None:
        require(binary.read_bytes() == expected.read_bytes(), "rebuilt library differs from the specified image")
    command(["codesign", "--verify", "--strict", binary])
    exports = ("makoto_encode_prepared", "makoto_prepare", "makoto_free")
    image = Image(binary)
    for symbol in exports:
        require(image.export_address("_" + symbol) == image.address("_" + symbol), "public entry mismatch")
    command([sys.executable, "-c", "import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]); "
             "[getattr(lib,symbol) for symbol in sys.argv[2:]]", binary, *exports])

    with tempfile.TemporaryDirectory() as reports:
        binding = Path(reports) / "encoder.json"
        machine = Path(reports) / "machine.json"
        environment = dict(os.environ, PYTHON=sys.executable)
        command([HERE / "release/benchmark_core.sh", binary, library_core, program, "--no-log", binding,
                 "--kamotsu", kamotsu], stdout=subprocess.DEVNULL, env=environment)
        command([HERE / "release/encoder_contracts.sh", stage, machine, "--image", binary, "--core", library_core,
                 "--kamotsu", kamotsu], stdout=subprocess.DEVNULL, env=environment)
        encoder = json.loads(binding.read_bytes())
        report = json.loads(machine.read_bytes())
    require(encoder["image_sha256"] == report["completion"]["image_sha256"], "encoder image changed")
    return dict(image=binary.name, image_sha256=encoder["image_sha256"], encoder=encoder, machine=report,
                source_ofuda=verified["ofuda"], source_obligations=source_goals, source_tree=source["sources"]["tree"],
                consumer_obligations=int(goals[0]), compiler_sha256=sha(compiler.read_bytes()),
                verifier_sha256=sha(kamotsu.read_bytes()), compiler_log_sha256=sha(build_log.read_bytes()),
                exports=list(exports))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("package", "compiler", "kamotsu", "ofuda", "core", "out"):
        parser.add_argument("--" + arg, required=True, type=lambda value: Path(value).resolve())
    parser.add_argument("--image", type=Path, help="require a byte-for-byte rebuild of this library")
    args = parse_source_verification(parser)
    args.out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(dir=args.out, prefix="proofs-"))
    report = qualify(stage, args.package, args.compiler, args.kamotsu, args.ofuda, args.core, args.image, args.review_flags)
    report["proof_directory"] = stage.name
    write_json(stage / "prepared-library.json", report)
    write_json(args.out / "prepared-library.json", report)
    print(f"Verified {report['image_sha256']} in {stage}")


if __name__ == "__main__":
    main()
