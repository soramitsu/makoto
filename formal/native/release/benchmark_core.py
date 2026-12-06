"""Bind the timed executable and its preflight proposition to the emitted benchmark Core."""

import argparse
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from macho import Image, require
from norito import digest, sha, write_json
from prepared import obligation


def bind_encoder(binary, library_core, benchmark_core):
    """Resolve the verified preflight against the public encoder in the emitted program."""
    encoded = benchmark_core.read_bytes().removesuffix(b"\n")
    program_id = digest("core", encoded)
    image = Image(binary)
    program = json.loads(encoded)
    main, = (fn for fn in program["fns"] if fn["name"] == {"module": "main", "name": "encode_prepared"})
    require(main["public"] and [p["mode"] for p in main["params"]] == ["RefMut", "Ref", "Ref", "Value"],
            "wrong benchmark entry ABI")
    calls = []
    for stmt in main["body"]:
        if call := stmt["kind"].get("Call"):
            fn = program["fns"][call["callee"]["Fn"]]["name"]
            calls.append(fn["module"] + "::" + fn["name"])
    require(calls == ["encoder::start", "encoder::write_text", "encoder::seal"],
            "benchmark entry calls a different codec")

    library_bytes = library_core.read_bytes().removesuffix(b"\n")
    benchmark_goal, benchmark_info = obligation(image, program, release=True)
    library_goal, library_info = obligation(image, json.loads(library_bytes), release=True)
    require(benchmark_goal == library_goal and benchmark_info == library_info,
            "benchmark Core and library Core yield different native preflight obligations")
    return {"image_sha256": sha(image.data), "benchmark_core": program_id,
            "library_core": digest("core", library_bytes), "entry_calls": calls,
            "preflight_proposition_sha256": sha(benchmark_goal.encode())}


def check(binary, library_core, benchmark_core, build_log):
    result = bind_encoder(binary, library_core, benchmark_core)
    log = build_log.read_text()
    ids = set(re.findall(r"\bCore (sha256:[0-9a-f]{64})(?:\)|$)", log, re.MULTILINE))
    require(ids == {result["benchmark_core"]}, "build log and benchmark Core identity differ")
    require(re.findall(r"^Benchmark executable SHA-256 ([0-9a-f]{64})$", log, re.MULTILINE)
            == [result["image_sha256"]], "build log identifies a different executable")
    return result | {"build_log_sha256": sha(build_log.read_bytes())}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "library_core", "benchmark_core", "build_log", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    result = check(args.image, args.library_core, args.benchmark_core, args.build_log)
    write_json(args.out, result)
    print(result["benchmark_core"])
