"""Transfer a replayed prepared-string proof between executables with identical loaded code and data."""

import argparse
from copy import copy
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "examples/norito/benchmark"))
from rust_reference import check_reference
from benchmark_result import check as timings
from macho import Image, require, span, unpack
from norito import sha, write_json
from prepared import obligation
from release.benchmark_core import check as bind_program


def normalized(image):
    """Mask the UUID, verified signature blob and compiler-assigned digits in local defined symbol names."""
    raw = image.data
    out = bytearray(raw)
    _, _, _, kind, count, cmdsize, _, _ = unpack("8I", raw)
    require(kind == 2, "expected a linked executable")
    table, position = {}, 32
    for _ in range(count):
        cmd, length = unpack("II", raw, position)
        if cmd in (2, 0x1B, 0x1D):
            require(cmd not in table, "duplicate UUID, signature or symbol table")
            table[cmd] = position, length
        position += length
    require(position == 32 + cmdsize and set(table) == {2, 0x1B, 0x1D}, "incomplete load commands")
    uuid, length = table[0x1B]
    require(length == 24, "invalid LC_UUID")
    out[uuid+8:uuid+24] = bytes(16)

    command, length = table[0x1D]
    off, size = unpack("II", raw, command + 8)
    linkedit = image._segment_named("__LINKEDIT")
    require(length == 16 and linkedit[3] <= off and off + size == len(raw)
            and off + size <= linkedit[3]+linkedit[4], "unbounded code signature")
    out[off:off+size] = bytes(size)

    command, length = table[2]
    symtab, nsyms, stroff, strsize = unpack("4I", raw, command + 8)
    require(length == 24 and linkedit[3] <= symtab <= symtab+nsyms*16 <= stroff <= stroff+strsize <= off,
            "unbounded static symbol table")
    strings = bytes(span(raw, stroff, strsize))
    for i in range(nsyms):
        strx, ty, _, _, _ = unpack("IBBHQ", raw, symtab + i*16)
        if ty != 0x0E:  # Mach-O N_SECT with local binding.
            continue
        end = strings.find(b"\0", strx)
        require(0 <= strx <= end < strsize, "invalid local symbol")
        name = strings[strx:end]
        if re.fullmatch(rb"_mk_fn[0-9]+", name):
            first = stroff+strx+len(b"_mk_fn")
            out[first:stroff+end] = bytes(stroff+end-first)
    return out


def check_translation(reference, candidate):
    a, b = normalized(reference), normalized(candidate)
    require(a == b, "instructions, constants or other linked executable bytes differ")
    # Every section, target address, dynamic loader binding and export used in the
    # native semantics has the same interpretation, including initially zero-filled data.
    for key in ("sections","segments","dylibs","bind_names","rebases","patches","exports","starts","data_in_code"):
        require(getattr(reference, key) == getattr(candidate, key), f"changed Mach-O {key}")
    for key in ("_makoto_encode_prepared","_mk_crc64_update"):
        require(reference.symbol(key) == candidate.symbol(key), f"changed entry {key}")
    require(reference.address("_mk_crc64_byte") == candidate.address("_mk_crc64_byte"), "changed CRC byte table")
    return {"linked_execution_sha256":sha(a), "identical_executable_instruction_bytes":candidate.text.size,
            "identical_file_backed_sections":sum(s.backed for s in candidate.sections),
            "same_dynamic_bindings":len(candidate.bind_names),
            "different_file_bytes":sum(x != y for x,y in zip(reference.data, candidate.data))}



def reject_mutations(image):
    """Check that a changed encoder, table byte or imported callee cannot reuse the proof."""
    failures = []
    text = image._segment_named("__TEXT")
    for symbol in ("_makoto_encode_prepared", "_mk_crc64_byte"):
        candidate = copy(image)
        changed = bytearray(image.data)
        changed[text[3]+image.address(symbol)-text[1]] ^= 1
        candidate.data = bytes(changed)
        try:
            check_translation(image, candidate)
        except ValueError as exc:
            require(str(exc) == "instructions, constants or other linked executable bytes differ",
                    "unexpected comparison failure")
            failures.append(symbol)
        else:
            raise ValueError("accepted changed native bytes")
    candidate = copy(image)
    candidate.bind_names = dict(image.bind_names)
    slot, = [pc for pc, name in image.bind_names.items() if name == ("_bzero",1,0)]
    candidate.bind_names[slot] = ("_memcpy",1,0)
    try:
        check_translation(image, candidate)
    except ValueError as exc:
        require(str(exc) == "changed Mach-O bind_names", "unexpected loader comparison failure")
        failures.append("_bzero")
    else:
        raise ValueError("accepted a different padding import")
    return failures

def run(reference_report, reference_digest, binary, core, program, log, short_log, out,
        *, build_log=None, require_faster=False, rust_checkout=None, rust_rlib=None):
    data = reference_report.read_bytes()
    require(sha(data) == reference_digest, "reference proof report digest differs")
    prior = json.loads(data)
    archive = reference_report.parent / prior["proof_directory"]
    original = archive / "string-benchmark"
    for path in (original, binary):
        subprocess.run(["codesign", "--verify", "--strict", path], check=True)
    reference, image = Image(original), Image(binary)
    digest = sha(reference.data)
    for name in ("preflight","crc64","crc64_progress","complete_frame","completion"):
        require(prior[name]["image_sha256"] == digest, f"wrong reference image in {name}")
    reference_core = (archive / "library.core.json").read_bytes()
    require(sha(reference_core) == prior["core_json_sha256"], "wrong reference Core")
    checked = check_translation(reference, image)
    old_goal = obligation(reference, json.loads(reference_core), release=True)
    current_goal = obligation(image, json.loads(core.read_bytes()), release=True)
    require(old_goal == current_goal, "the current Core yields a different preflight obligation")
    build_logs = [p for p in (log, short_log) if "Core sha256:" in p.read_text()]
    if build_log is not None and build_log not in build_logs:
        build_logs.append(build_log)
    require(build_logs, "a build log identifying the benchmark executable and its Core is required")
    programs = [bind_program(binary, core, program, p) for p in build_logs]
    main = programs[0]
    require((rust_checkout is None) == (rust_rlib is None),
            "supply both the Iroha checkout and the Rust release rlib for a reference check")
    rust_reference = None
    if rust_checkout is not None:
        for original in build_logs:
            reference_build = check_reference(original, rust_checkout, rust_rlib)
            require(rust_reference is None or rust_reference == reference_build,
                    "the original build logs identify different Rust references")
            rust_reference = reference_build
    standard = timings(binary, log, "standard", require_all_faster=require_faster)
    short = timings(binary, short_log, "short", require_all_faster=require_faster)
    result = {"method":"same modeled Mach-O program and Core preflight as the referenced native proof",
              "image_sha256":sha(image.data), "reference_image_sha256":digest,
              "reference_report_sha256":reference_digest, "reference_report":str(reference_report.resolve()),
              **checked, "mutation_controls":reject_mutations(image), "benchmark_program":main, "complete_frame":prior["complete_frame"]["property"],
              "domain":prior["complete_frame"]["domain"], "completion_domain":prior["completion"]["domain"],
              "completion_partitions":prior["completion"]["partitions"],
              "crc64_progress_obligation":prior["crc64_progress"]["obligation_sha256"],
              "timings":standard, "short_timings":short}
    if rust_reference is not None:
        result["rust_reference"] = rust_reference
    out.parent.mkdir(parents=True, exist_ok=True)
    write_json(out, result)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("reference-report","image","core","benchmark-core","log","short-log","out"):
        p.add_argument("--"+key, type=Path, required=True)
    p.add_argument("--reference-sha256", required=True, help="digest of an independently replayed benchmark proof report")
    p.add_argument("--build-log", type=Path, help="original compiler log when retiming an existing executable")
    p.add_argument("--require-faster", action="store_true", help="require every process/case median to beat Rust on both clocks")
    p.add_argument("--rust-checkout", type=Path, help="check the original Iroha revision and crates/norito contents")
    p.add_argument("--rust-rlib", type=Path, help="the release Norito rlib used to link the Rust reference")
    a = p.parse_args()
    r = run(a.reference_report, a.reference_sha256, a.image, a.core, a.benchmark_core, a.log, a.short_log, a.out,
            build_log=a.build_log, require_faster=a.require_faster, rust_checkout=a.rust_checkout, rust_rlib=a.rust_rlib)
    print(f"Transferred {len(r['completion_partitions'])} return proofs across {r['identical_executable_instruction_bytes']} identical instruction bytes")
