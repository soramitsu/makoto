"""Verify the public native string encoder emitted for examples/norito/native_string."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

NATIVE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(NATIVE))
from crc64_machine import check as crc64
from flow import words
from macho import Image, require
from norito import digest, sha, write_json
from prepared_frame import FORMAL, verify_case
from release import public_library_preflight as guard
from release.crc64_progress import run as crc_progress
from release.public_library_frame import ENCODE, LibraryFrame

# The release proof is for this reviewed public source and its exact dependency Core.
EXAMPLE_CORE = "sha256:6c23affb22e8c857a686f6170db4e6c3e880eb18fc502f7ebde8a4c90bedd273"


def source_identity(data):
    identity = digest("core", data.removesuffix(b"\n"))
    require(identity == EXAMPLE_CORE, "expected the reviewed native_string source and dependency Core")
    program = json.loads(data)
    entry, = (f for f in program["fns"] if f["name"] == {"module":"strings","name":"encode"})
    require(entry["public"] and [p["mode"] for p in entry["params"]] == ["RefMut","Ref","Ref","Value"],
            "wrong public string ABI")
    calls = [program["fns"][s["kind"]["Call"]["callee"]["Fn"]]["name"]
             for s in entry["body"] if "Call" in s["kind"]]
    require(calls == [{"module":"encoder","name":name} for name in ("start","write_text","seal")],
            "different public encoder composition")
    return program, identity


def mutations(image, core, folder):
    address, body = image.symbol(ENCODE)
    # Check the real export, linkage and source types before replacing physical words.
    require(image.export_address(ENCODE) == address, "export differs from symbol")
    first = image.text.offset + address - image.text.addr
    class Invalid(LibraryFrame):
        valid_schema = False

    checks = [
        ("stored-length-base", 21, 0xf8686855, 0xf8686875, None),
        ("output-capacity-base", 33, 0xf9400413, 0xf9400433, None),
        ("compact-prefix-store-source", 77, 0x38286a8a, 0x38286a9f, LibraryFrame),
        ("schema-length", 147, 0xf10042ff, 0xf10046ff, LibraryFrame),
        ("refusal-copy-count", 154, 0xaa1603e2, 0xaa1503e2, Invalid),
    ]
    rejected = []
    for name, index, before, after, model in checks:
        require(words(body)[index] == before, "changed control instruction " + name)
        data = bytearray(image.data)
        struct.pack_into("<I", data, first + 4 * index, after)
        file = folder / "mutation.dylib"
        file.write_bytes(data)
        changed = Image(file)
        try:
            if model is None:
                guard.obligation(changed, core, ENCODE)
            else:
                model(changed, 23, 1, False).finish()
        except (ValueError, KeyError, StopIteration):
            rejected.append(name)
        else:
            raise ValueError("accepted altered native operation " + name)
    file.unlink()
    return rejected


def run(image_file, core_file, out, archive=None, jobs=3):
    require(1 <= jobs <= 32, "expected 1..32 proof workers")
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as work:
        stage = Path(work) / "proofs"
        stage.mkdir()
        binary = stage / "libnorito_string.dylib"
        core_path = stage / "library.core.json"
        shutil.copyfile(image_file, binary)
        shutil.copyfile(core_file, core_path)
        core, identity = source_identity(core_path.read_bytes())
        image = Image(binary)
        image_id = sha(image.data)
        controls = mutations(image, core, stage)
        prefix = guard.run(binary, core_path, stage / "preflight", ENCODE)
        cadical = subprocess.check_output(["lake","env","which","cadical"], cwd=FORMAL, text=True).strip()
        tasks = [(f"{family}-{name}-{align}", length, width, align, valid)
                 for align in (8,16,32,64)
                 for name,length,width in (("empty",0,1),("1byte",23,1),("2byte",300,2),("3byte",20000,3))
                 for family,valid in (("admitted",True),("schema-refused",False))]

        def check_path(task):
            name, length, width, align, valid = task
            class Case(LibraryFrame):
                alignment_sample = align
                valid_schema = valid
            counts = {}
            def finished(_, state):
                counts.update(caller_instructions=state.caller_instructions, crc_calls=state.crc_calls,
                              darwin_bzero_calls=state.zero_calls)
            verify_case(image, stage/"frame", cadical, (name,length,width,align!=8,None),
                        archive, Case, finished)
            folder = stage / "frame" / name
            return name, dict(counts, obligation_sha256=sha((folder/"FrameCandidate.lean").read_bytes()),
                              cnf_sha256=sha((folder/"problem.cnf").read_bytes()),
                              lrat_sha256=sha((folder/"refutation.lrat").read_bytes()))

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            paths = dict(pool.map(check_path, tasks))
        checksum = crc64(binary, "_mk_crc64_update", True, stage / "crc")
        termination = crc_progress(binary, None, stage / "crc-progress")
        require(all(item["image_sha256"] == image_id for item in (prefix,checksum,termination)),
                "mixed native image identities")
        report = {
            "image_sha256":image_id, "canonical_core":identity, "symbol":ENCODE,
            "entry_address":image.address(ENCODE), "preflight":prefix, "partitions":paths,
            "crc64":checksum, "crc64_progress":termination, "rejected_mutations":controls,
            "domain":"initialized disjoint Darwin ABI loans, a valid Text, immutable descriptors and borrowed input",
            "runtime_assumptions":["Darwin memcpy copies its disjoint ranges and returns", "Darwin bzero zeroes its range and returns"],
            "property":"bad alignment, capacity or stored length returns zero before writing; otherwise a 16-byte schema writes the compact frame and returns its size, and a rejected schema writes only the compact length and text before returning zero",
            "proof_scope":"strings::encode and its linked checksum helper on the modeled ARM64 subset",
            "complete_native_codegen":False,
        }
        published = Path(tempfile.mkdtemp(prefix="proofs-", dir=out))
        report["proof_directory"] = published.name
        write_json(stage/"qualification.json", report)
        stage.replace(published)
        write_json(out/"qualification.json", report)
        return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("image","core","out"):
        parser.add_argument("--"+flag, required=True, type=Path)
    parser.add_argument("--replay-frame", type=Path, help="replay the emitted CNFs against archived LRAT files")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    report = run(args.image, args.core, args.out.resolve(), args.replay_frame, args.jobs)
    print("Verified", report["image_sha256"], len(report["partitions"]), "encoder paths")
