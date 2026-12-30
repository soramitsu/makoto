#!/usr/bin/env python3
"""Compare native runs of pinned Arm emulator C from two Sail revisions.

Compilation is local. All inputs to the model are computed from the pinned
retail link and seed. Archive mode never executes a stored binary.
Use --branch-probe for reset and instruction cases, --branch-profile for guard effects.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import gzip
from hashlib import sha256
import os
import stat
import json
from pathlib import Path
import re
from struct import pack
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import vector_segmented as split
else:
    import vector_segmented as split

sail = split.sail
check, digest, read = split.check, split.digest, split.read
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)
CHECKED = "def1dc60e92ac77e6f5ddc23687cd6d5e4e20e8e9d28f689477fe593ea584d50"
NEW_MODEL = "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748"
NEW_RUNTIME = {
    "cJSON.c": "b948c32c8f08d795e4f95407f58995a2b4cce883c455c4a467b38b83e6c3d79d",
    "cJSON.h": "fda63720ffad1d007802f62204831018d167084c26e2ce08ad36f11529a90682",
    "sail_config.c": "fd0c2bcd988f94a323899813a651a280f0b960d9a634e4cc38d7fed28fa6bc17",
    "sail_config.h": "785fcaedea02c71cda98d00b228cdba937b7ced104169ba32cc22f2a95a99197",
    "elf.c": "a668ebf5d39e07ab2d7ac1db6d53b532cdf7ff6965bf80fe6ec8d3ca9c390bd2",
    "elf.h": "b9fa7bbb0320f020caf9dfb3120a1ef7f77af1398dc10f67cf2ce9379d7b982d",
    "rts.c": "e7a88067489aa4f98ef023ae2700f01222d2b8a2cd15f2943b732272fb88b47a",
    "rts.h": "d04b6923628ebf4f7667ede697434411b2de0b766b23ab3dca5936fed3608bd7",
    "sail.c": "d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52",
    "sail.h": "59fe021abb80ec89b166001569e13f00fee5d5db0619f028ce946b5520144b46",
    "sail_failure.c": "65550d3c8037a09cdfe06a813159465076512582605627c69b269fdcb57e86cf",
    "sail_failure.h": "6efe77b0649475421578068a22b40807af896281233e12a0a02c9061b3bdaaf4",
}
PACKET_BYTES = 1_303_714_456
PACKETS = "365bb50d3349777e42fa3f2c55e4c2510e9e90604680e1ef13b5c2563db6fd27"
SEGMENTS = "3d242f8c4c4a35fb6ca42c0a7af5235ff359845e628f7e53bf3c6005bfe221cd"
KINDS = ("DIRCALL", "DIR", "RET", "RESET", "UNKNOWN")
CALL, DIRECT, RET, RESET, UNKNOWN = range(5)


def pinned(path, size, expected):
    data = read(path, size, "invalid input "+path.name)
    check(digest(data) == expected, "different input "+path.name)
    return data


def change(source, before, after, count=1):
    check(source.count(before) == count, "changed observation site "+before)
    return source.replace(before, after)


def instrument(rts):
    """Observe the low byte of each runtime store and the returned load value."""
    source = rts.decode()
    for signature in ("uint64_t read_mem(uint64_t address)",
                      "void write_mem(uint64_t address, uint64_t byte)"):
        result, name = signature.split(" ", 1)
        source = change(source, signature, f"static {result} observed_{name}")
    return source.encode()+b"""
extern void observe_byte(uint64_t, uint64_t, bool);
uint64_t read_mem(uint64_t address) {
  uint64_t result = observed_read_mem(address);
  observe_byte(address, result, false);
  return result;
}
void write_mem(uint64_t address, uint64_t byte) {
  observed_write_mem(address, byte);
  observe_byte(address, byte, true);
}
"""


def adapter(model, continuous):
    """Supply model-specific types extracted from the pinned generated C."""
    enum = re.findall(rb"^enum zBranchType \{ [^{}\n]+ \};", model, re.M)
    check(len(enum) == 1, "missing branch type")
    files = {"kind.h": enum[0]+b"\n", "arm_snapshot.h": sail.header(model).encode()}
    return files | observer_inputs(continuous)


def observer_inputs(continuous):
    """Keep the existing adapter's single step loop and transport protocol."""
    files = {name: (HERE/name).read_bytes() for name in ("vector_trace.h", "regenerated_run.h")}
    # Keep the prior packet format. This adapter dereferences live GMP
    # storage directly and makes no heap-instrumentation claim.
    observer = (HERE/"step_stream.h").read_text()
    observer = change(observer, "size_t i = sail_heap_index(z_Z.data, z_Z.len, sizeof(*z_Z.data), r);",
                      'require_ok(z_Z.data && r < 32 && z_Z.data[r].bits, "vector storage");\n'
                      '    size_t i = r;')
    observer = change(observer, "mpz_ptr z = sail_heap_bits(z_Z.data[i].bits, 0);",
                      "mpz_ptr z = *z_Z.data[i].bits;")
    files["step_stream.h"] = observer.encode()
    header = (HERE/"vector_continuous.h").read_text()
    main = (HERE/"vector_sail.c").read_text()
    if continuous:
        header = '#include "regenerated_run.h"\n'+header
        header = change(header, "    initialize();", "    initialize(); begin_cuts();")
        header = change(header, "zstep_model(UNIT);",
                        "step_start(); zstep_model(UNIT); step_save(); observe_cut();")
        header = change(header, "model_fini();", "end_cuts(); model_fini();")
        files["vector_continuous.h"] = header.encode()
    else:
        # Sample the same 44 controls on segmented requests as at continuous cuts.
        preamble = "#include <string.h>\n"+header[header.index("extern struct zFPCR_Type"):
                                                     header.index("unsigned trace_index;")]
        fields = header[header.index("enum { CONTROLS"):header.index("static void begin_observation")]
        run = "static void run(uint64_t pc) {"
        main = change(main, run, '#include "regenerated_run.h"\n'+preamble+fields+run)
        main = change(main, "trace_begin(spans, inputs, stop);",
                      "trace_begin(spans, inputs, stop);\n    observe_controls(); begin_cuts();")
        main = change(main, "zstep_model(UNIT);",
                      "step_start(); zstep_model(UNIT); step_save(); observe_controls(); observe_cut();")
        main = change(main, "trace_finish();", """trace_finish();
    end_cuts();
    FILE *f = fopen("control.bin", "wbx");
    require_ok(f && fwrite(&samples, sizeof(samples), 1, f) == 1 &&
               fwrite(baseline, sizeof(baseline), 1, f) == 1 &&
               fwrite(deviations, sizeof(deviations), 1, f) == 1 &&
               !fclose(f), "write control samples");""")
    files["vector_sail.c"] = main.encode()
    return files


def load_model(path, recent):
    if recent:
        return pinned(path, 512 << 20, NEW_MODEL)
    model = gzip.decompress(pinned(path, 20 << 20, sail.SNAPSHOT))
    check(digest(model) == sail.MODEL, "different snapshot C")
    return model


def prepare(work, model, runtime, recent, continuous):
    inputs = NEW_RUNTIME if recent else sail.LIB
    files = {name: pinned(runtime/name, 1 << 20, pin) for name, pin in inputs.items()}
    files["rts.c"] = instrument(files["rts.c"])
    files.update(adapter(model, continuous))
    files["armv9.c"] = model
    for name, data in files.items():
        (work/name).write_bytes(data)
    return {name: digest(data) for name, data in files.items()}


def flags(gmp):
    return ["clang", "-I", str(gmp.resolve()/"include"), "-DHAVE_SETCONFIG"]


def compile_model(work, gmp):
    subprocess.run(flags(gmp)+["-O0", "-w", "-Dmain=armv9main", "-c", "armv9.c"],
                   cwd=work, check=True)


def link(work, gmp, continuous):
    cmd = flags(gmp)+["-DMAKOTO_SAIL_TRACE"]
    if continuous:
        cmd.append("-DMAKOTO_SAIL_CONTINUOUS")
    extra = ["sail_config.c", "cJSON.c"] if (work/"sail_config.h").is_file() else []
    prog = work/"sail-steps"
    subprocess.run(cmd+["-O2", "-o", str(prog), "vector_sail.c", "armv9.o",
                        "elf.c", "rts.c", "sail.c", "sail_failure.c", *extra,
                        "-L", str(gmp.resolve()/"lib"), "-lgmp", "-lz"], cwd=work, check=True)
    return prog.resolve()


CHECKER = "reconciliation/regenerated_branches"


def action(word, pc):
    """One transfer in the instruction-offset coordinate system."""
    item, = json.loads(run_checker(CHECKER, ["actions"], [pack("<II", word, pc)]))
    return None if item is None else tuple(item)


def branch_samples(trial, indices):
    """Project both model revisions from the same linked image and raw PC streams."""
    selected = list(indices)
    plan = trial.plan
    stops = b"".join(pack("<q", plan["segments"][i]["stop"]-plan["base"]) for i in selected)
    data = [trial.live[2][1], stops, *(trial.pcs[i] for i in selected)]
    header, states = run_checker(CHECKER, ["samples"], data).split(b"\n", 1)
    size = 1+sum(len(trial.pcs[i])//4 for i in selected)
    check(len(states) == 2*size, "wrong branch sample count")
    return states[:size], states[size:], json.loads(header)


# Independent control profile used by the regenerated-model encoder
# and the memory-alignment proof. The packet reader has its own table.
FIELDS = ("A ALLINT BTYPE D DIT E EL EXLOCK F GE I IL IT J M PAN PM PPEND Q SM SP SS SSBS "
          "T TCO UAO ZA nRW SCR_EL3 HCR_EL2 CPTR_EL3 CPTR_EL2 CPACR_EL1 MAIR_EL1 "
          "TCR_EL1 SCTLR_EL1 ID_AA64MMFR0_EL1 FPCR FPSR TTBR0_EL1_len TTBR0_EL1_lo "
          "TTBR0_EL1_hi Z_count have_exception").split()
CONTROLS = dict.fromkeys(FIELDS, 0)
CONTROLS.update(A=1, D=1, F=1, I=1, SCR_EL3=0x501, HCR_EL2=1 << 31,
                CPTR_EL2=0x33ff, CPACR_EL1=3 << 20, MAIR_EL1=0xff, TCR_EL1=0x0280993519,
                SCTLR_EL1=0x30d00805, ID_AA64MMFR0_EL1=0x2200132310201127,
                TTBR0_EL1_len=128, TTBR0_EL1_lo=0x40000000, Z_count=32)


def controls(samples):
    return sail.pack(samples, *(CONTROLS[k] for k in FIELDS), *([0]*44))


def reference(trial, folder):
    """Validate the existing native trace against the independent verifier."""
    prior = json.loads(pinned(folder/"checked.json", 1 << 20, CHECKED))
    # This subreport is about the original object graph only.
    del prior["registers"]
    check(split.verify_continuous(trial, folder/"run") == prior, "different native reference")
    return prior


def same_trace(actual, old):
    # Compare the full visible packet, every PC offset, counts and byte masks.
    packets = split.read_segment(actual)
    for name, current, previous in zip(("state", "PC", "memory"), packets,
                                      split.read_segment(old), strict=True):
        check(current == previous, f"different {name} trace in {actual.name}")
    return packets


def cases(mode):
    return json.loads(run_checker(CHECKER, ["cases", mode], []))


def execute(prog, trial, folder, mode, jobs):
    if mode == "continuous":
        image, _ = split.boot_image(trial.live, trial.columns)
        split.execute_continuous(prog, folder, image)
        return
    folder.mkdir()

    def run(i):
        split.run(prog, folder/str(i), trial.request(i))
        print("Completed", folder.name, i, flush=True)

    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(run, sorted(cases(mode), key=lambda i: -len(trial.pcs[i]))))


def packet_spans(source, plan):
    """Stream consecutive raw packets, retaining at most one segment plus
    lookahead. Only use results after checking the entire source digest."""
    data = b""
    cursor = 0
    done = False
    content = sha256()
    limit = 16+255+9*(64+97)
    for count in plan:
        block = bytearray()
        start = cursor
        for _ in range(count):
            if not done and cursor+limit > len(data):
                block.extend(data[start:cursor])
                chunk = source.read(4 << 20)
                content.update(chunk)
                data = data[cursor:]+chunk
                done = not chunk
                start = cursor = 0
            check(cursor+16 <= len(data), "short packet header")
            n = data[cursor+13]
            k = data[cursor+15]
            check(n <= 64 and k <= 97 and data[cursor+14] <= 1, "bad packet extent")
            cursor += 16+data[cursor+12]+9*(n+k)
            check(cursor <= len(data), "short packet body")
        block.extend(data[start:cursor])
        yield block
    check(cursor == len(data) and not source.read(1), "trailing packet data")
    check(content.hexdigest() == PACKETS, "different instruction archive")


def open_stream(path):
    f = os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb")
    info = os.fstat(f.fileno())
    if not stat.S_ISREG(info.st_mode) or info.st_size != PACKET_BYTES:
        f.close()
        raise ValueError("wrong instruction stream size")
    return f


def packet_check(archive, trial, root, indices, continuous):
    """The reference is read only after child termination. It never steers execution."""
    reports = []
    counts = [s["steps"] for s in trial.plan["segments"]]
    check(len(counts) == split.N and sum(counts) == split.STEPS, "schedule size")
    check(not continuous or indices == list(range(split.N)), "incomplete continuous run")
    with ExitStack() as files:
        source = files.enter_context(open_stream(archive/"run"/"instructions.bin"))
        if continuous:
            recorded = files.enter_context(open_stream(root/"instructions.bin"))
        offset = 0
        for i, block in enumerate(packet_spans(source, counts)):
            if i in indices:
                raw = recorded.read(len(block)) if continuous else read(
                    root/str(i)/"instructions.bin", len(block), "wrong packet size")
                check(raw == block, f"ordered event or bank mismatch in segment {i}")
                reports.append(dict(index=i, steps=counts[i], offset=offset,
                                    size=len(block), sha256=digest(block)))
            offset += len(block)
        check(offset == PACKET_BYTES and [s["index"] for s in reports] == indices,
              "wrong checked packet coverage")
        if continuous:
            check(not recorded.read(1), "extra live packets")
    return reports


def check_observations(root, trial, indices, recent):
    old, new, taken = branch_samples(trial, indices)
    expected = new if recent else old
    observed = read(root/"branches.bin", len(expected), "invalid branch record")
    check(observed == expected, "unexpected raw branch states")
    control = read(root/"control.bin", 712, "invalid controls")
    check(control == controls(len(expected)), "different controls")
    # Initial PC followed by 31 GPRs, SP, NZCV and the low 128 bits of 32 Zs.
    encoded = trial.request(indices[0])
    bank = read(root/"bank.bin", 784, "missing initial bank")
    check(bank == encoded[:8]+encoded[40:816], "wrong initial register bank")
    return dict(segments=indices, steps=len(expected)-1, taken=taken,
                boot=KINDS[observed[0] & 7], final=KINDS[observed[-1] & 7],
                branch_sha256=digest(observed), control_sha256=digest(control),
                bank_sha256=digest(bank), differences_from_snapshot=sum(
                    a != b for a, b in zip(old, observed, strict=True)))


def stitch(streams):
    """Rebuild the continuous branch kinds from separate process captures."""
    parts = list(streams)
    sizes = b"".join(pack("<Q", len(part)) for part in parts)
    header, merged = run_checker(CHECKER, ["stitch"], [sizes, b"".join(parts)]).split(b"\n", 1)
    return bytearray(merged), json.loads(header)


def check_stitch(trial, root, observed):
    source = pinned(HERE/"BranchSegments.lean", 1 << 20, SEGMENTS)
    found = re.findall(rb"^def cuts : List Nat :=\s*(\[[0-9,\s]+\])", source, re.M)
    check(len(found) == 1, "missing projected partition")
    cuts = json.loads(found[0])
    plan = trial.plan["segments"]
    check(cuts == [s["steps"] for s in plan] == [s["steps"] for s in observed],
          "wrong projected partition")
    check(all(x["stop"] == y["start"] for x, y in zip(plan[:-1], plan[1:], strict=True)),
          "inconsistent PC at segment cut")

    def streams():
        for i, record in enumerate(observed):
            check(record["segments"] == [i], "segments out of order")
            yield pinned(root/str(i)/"branches.bin", cuts[i]+1, record["branch_sha256"])

    derived, changed = stitch(streams())
    _, predicted, taken = branch_samples(trial, list(range(split.N)))
    check(len(derived) == split.STEPS+1 and derived == predicted, "wrong spliced wire")
    return dict(proof_sha256=SEGMENTS, schedule_sha256=trial.plan["sha256"],
                steps=cuts, omitted_resets=len(cuts)-1, changed_fallthroughs=changed,
                samples=len(derived), branch_sha256=digest(derived), taken=taken)


def verify(trial, prior, original, packets, root, mode, recent):
    indices = cases(mode)
    continuous = mode == "continuous"
    if continuous:
        request, opening = split.boot_image(trial.live, trial.columns)
        check(digest(request) == prior["request_sha256"], "different boot data")
        check(read(root/"opening.bin", len(opening), "bad boot") == opening,
              "different opening state")
        split.check_stops(trial.plan, read(root/"steps.log", 4096, "invalid stops"))
    records = []
    for i in indices:
        trace = same_trace(root/str(i), original/"run"/str(i))
        record = split.validate(trial, i, *trace)
        request_hash = record.pop("request_sha256")
        check(record == prior["segments"][i], f"changed native observation {i}")
        records.append(dict(index=i, request=None if continuous else request_hash,
                            pc=record["trace"]["sha256"], response=record["response_sha256"],
                            memory=record["memory"]["sha256"]))
        if i == split.N-1:
            _, exit_state = split.response(trace[0], trial.spans(i))
            check(exit_state.result.hex() == prior["result"] and exit_state.registers["pc"] == 0x340000000,
                  "different publication")

    observed = [check_observations(root, trial, indices, recent)] if continuous else [
        check_observations(root/str(i), trial, [i], recent) for i in indices]
    details = packet_check(packets, trial, root, indices, continuous)
    steps = sum(p["steps"] for p in details)
    check(sum(p["steps"] for p in observed) == steps, "wrong number of branch samples")
    check(observed[-1]["final"] == ("RET" if recent else "DIRCALL"), "wrong return kind")
    optional = {}
    if recent and mode == "segments":
        optional["derived_splice"] = check_stitch(trial, root, observed)
    return dict(mode=mode, steps=steps, samples=steps+len(observed),
                full_schedule=indices == list(range(split.N)), uninterrupted=continuous,
                final_pc=exit_state.registers["pc"], result=exit_state.result.hex(),
                reference_sha256=CHECKED, visible=records,
                packet_reference_sha256=PACKETS, matched_packets=details,
                packet_bytes=sum(p["size"] for p in details), observations=observed,
                boot_sha256=prior["request_sha256"] if continuous else None, **optional)


def versions(recent):
    return dict(profile="regenerated" if recent else "snapshot",
                model_sha256=NEW_MODEL if recent else sail.MODEL,
                runtime_sources=NEW_RUNTIME if recent else sail.LIB,
                observation_sources={name: digest((HERE/name).read_bytes()) for name in
                                     ("regenerated_run.h", "step_stream.h", "vector_sail.c",
                                      "vector_continuous.h", "vector_trace.h")})


def measure(trial, args, recent):
    continuous = args.mode == "continuous"
    with TemporaryDirectory(prefix="makoto-arm-") as tmp:
        work = Path(tmp)
        inputs = prepare(work, load_model(args.model, recent), args.runtime, recent, continuous)
        compile_model(work, args.gmp)
        prog = link(work, args.gmp, continuous)
        build = dict(inputs=inputs, object_sha256=digest((work/"armv9.o").read_bytes()),
                     executable_sha256=digest(prog.read_bytes()))
        split.write(args.out/"build.json", build)
        execute(prog, trial, args.out/"run", args.mode, args.jobs)


def observer_hashes(continuous):
    return encoded({k: digest(v) for k, v in observer_inputs(continuous).items()})


def compare_recordings():
    """Supply fresh independent replay observations to the Makoto comparison."""
    parser = argparse.ArgumentParser(description="Compare all four retail recordings as data")
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    dest = parser.add_mutually_exclusive_group(required=True)
    dest.add_argument("--out", type=Path)
    dest.add_argument("--check", type=Path)
    args = parser.parse_args(sys.argv[2:])
    if args.out and (args.out.exists() or args.out.is_symlink()):
        parser.error("choose a new output file")
    machine = args.evidence/"niuepay-machine"
    original = machine/"continuous"
    trial = split.propose(args.evidence)
    prior = reference(trial, original)
    rows = [encoded(trial.plan["sha256"]), observer_hashes(False), observer_hashes(True)]
    for recent in (False, True):
        for mode in ("segments", "continuous"):
            name = mode if recent else "snapshot-"+mode
            print("Checking", name, flush=True)
            rows.append(encoded(versions(recent) | verify(
                trial, prior, original, machine/"retail-steps", args.archive/name/"run", mode, recent)))
    command = ["compare", args.archive, "--check" if args.check else "--out", args.check or args.out]
    sys.stdout.buffer.write(run_checker(CHECKER, command, [b"["+b",".join(rows)+b"]"]))


def observe():
    """Collect branch, build and packet observations from the live readers."""
    from io import BytesIO
    from types import SimpleNamespace
    from unittest.mock import patch

    def align(parts, live, recent):
        sizes = b"".join(pack("<Q", len(p)) for p in parts)
        profile = "regenerated" if recent else "snapshot"
        return json.loads(run_checker(CHECKER, ["aligned", profile], [sizes, b"".join(parts), live]))

    def difference(old, new):
        return json.loads(run_checker(CHECKER, ["difference"], [old, new]))

    def canonical(value):
        return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False)+"\n").encode()

    def provenance(root, report):
        return json.loads(run_checker(CHECKER, ["provenance", root], [encoded(report), observer_hashes(False)]))

    run = sys.modules[__name__]
    inputs = json.loads(run_checker(CHECKER, ["stimuli"], []))
    facts, replies = [], []

    def record(operation, *args):
        try:
            operation(*args)
        except ValueError as error:
            replies.append(str(error))
        else:
            replies.append(None)

    facts.append([action(*pair) for pair in inputs["transfers"][:4]])
    for pair in inputs["transfers"][4:]:
        record(action, *pair)
    words = pack("<4I", *inputs["code"])
    trial = SimpleNamespace(live=[None, None, (0, words)], pcs=[pack("<4I", 0, 4, 8, 12)],
                            plan={"base": 0, "segments": [{"stop": 0x340000000, "steps": 4}]},
                            request=lambda _: bytes(816))
    prior, recent, taken = branch_samples(trial, [0])
    facts.append([list(prior), list(recent), taken])
    skipped = SimpleNamespace(**(vars(trial) | {"pcs": [pack("<2I", 0, 8)]}))
    record(branch_samples, skipped, [0])
    skipped.live = [None, None, (0, bytes(16))]
    record(branch_samples, skipped, [0])
    streams = list(map(bytes, inputs["pieces"]))
    merged, changes = stitch(streams)
    empty, none = stitch([])
    facts.append([list(merged), changes, list(empty), none])
    for invalid in inputs["restarts"]:
        record(stitch, [*streams, bytes(invalid)])
    record(check_stitch, trial, None, [{"steps": 4}])

    old, new = map(bytes, inputs["profiles"])
    parts = [new[:4], bytes([11, 4, 10])]
    aligned = align(parts, new, True)
    facts.append([aligned["changed_fallthroughs"], aligned["continuous_kind_samples"],
                  align([old[:4], old[3:]], old, False)["last"], difference(old, new)])
    for changed in (old[:-1], old+b"\0", old[:1]+b"\0"+old[2:], old[:-1]+b"\x18"):
        record(difference, changed, new)
    record(align, parts, old, False)
    record(align, parts, new[:4]+bytes([4, 10]), True)
    record(align, parts, b"".join(parts), True)
    record(align, [bytes([11, 15])], bytes([11, 15]), True)

    with TemporaryDirectory(prefix="branch-recordings-") as tmp:
        root = Path(tmp)
        report = {"uninterrupted": False, "observations": []}
        for i, piece in zip((0, 32), parts, strict=True):
            (root/str(i)).mkdir()
            (root/str(i)/"branches.bin").write_bytes(piece)
            report["observations"].append(dict(segments=[i], steps=len(piece)-1, branch_sha256=digest(piece)))
        facts.append(run_checker(CHECKER, ["recordings", root], [encoded(report)]) == b"".join(parts))
        (root/"32/branches.bin").write_bytes(bytes([11, 4, 8]))
        record(run_checker, CHECKER, ["recordings", root], [encoded(report)])

        report = versions(False) | {"uninterrupted": False}
        build = json.loads((HERE/"regenerated_branches/fixtures/snapshot-build.json").read_bytes())
        items = build["inputs"]
        path = root/"build.json"
        path.write_bytes(canonical(build))
        facts.append(provenance(root, report) == build)
        path.write_bytes(canonical(build)+b" ")
        record(provenance, root, report)
        for key in inputs["build"]:
            path.write_bytes(canonical(build | {"inputs": items | {key: "0"*64}}))
            record(provenance, root, report)
        path.write_bytes(canonical(build | {"object_sha256": "invalid"}))
        record(provenance, root, report)

        (root/"bank.bin").write_bytes(bytes(784))
        (root/"branches.bin").write_bytes(recent)
        (root/"control.bin").write_bytes(controls(5))
        facts.append(check_observations(root, trial, [0], True)["final"])
        record(check_observations, root, trial, [0], False)
        for index, mask in inputs["hints"]:
            changed = bytearray(recent)
            changed[index] ^= mask
            (root/"branches.bin").write_bytes(changed)
            record(check_observations, root, trial, [0], True)
        (root/"branches.bin").write_bytes(recent)
        (root/"control.bin").write_bytes(controls(4))
        record(check_observations, root, trial, [0], True)
        (root/"control.bin").write_bytes(controls(5))
        (root/"bank.bin").write_bytes(bytes(783)+b"x")
        record(check_observations, root, trial, [0], True)

    first = pack("<QI4B", 4, inputs["code"][0], 1, 1, 1, 2)+bytes(28)
    second = bytes(16)
    data = first+second
    with patch.object(run, "PACKETS", digest(data)):
        complete = list(packet_spans(BytesIO(data), [1, 1])) == [first, second]
        for index, *replacement in inputs["headers"]:
            changed = data[:index]
            if replacement:
                changed += bytes(replacement)+data[index+1:]
            record(list, packet_spans(BytesIO(changed), [1, 1]))

    packet = pack("<QI4B", 4, 0, 2, 1, 0, 1)+bytes(20)
    data = packet*120000
    with patch.object(run, "PACKETS", digest(data)):
        pieces = list(packet_spans(BytesIO(data), [116508, 3492]))
        facts.append([complete, pieces == [packet*116508, packet*3492]])

    def event(pc):
        return pack("<QI4B", pc, 0, 1, 1, 0, 1)+bytes([128])+bytes(18)

    first, last = event(4), event(8)
    both = first+last
    trial = SimpleNamespace(plan={"segments": [{"steps": 1}, {"steps": 1}]})
    with (TemporaryDirectory(prefix="packet-recordings-") as tmp, patch.object(split, "N", 2),
          patch.object(split, "STEPS", 2), patch.object(run, "PACKET_BYTES", len(both)),
          patch.object(run, "PACKETS", digest(both))):
        root = Path(tmp)
        (root/"run").mkdir()
        (root/"run/instructions.bin").write_bytes(both)
        (root/"instructions.bin").write_bytes(both)
        for i, piece in enumerate((first, last)):
            (root/str(i)).mkdir()
            (root/str(i)/"instructions.bin").write_bytes(piece)
        continuous = packet_check(root, trial, root, [0, 1], True)
        segments = packet_check(root, trial, root, [0, 1], False)
        facts.append([continuous == segments, continuous[1]["offset"]])
        record(packet_check, root, trial, root, [1, 0], False)
        for offset in inputs["events"]:
            changed = bytearray(last)
            changed[offset] ^= 1
            (root/"1/instructions.bin").write_bytes(changed)
            record(packet_check, root, trial, root, [1], False)
        (root/"instructions.bin").write_bytes(last+first)
        record(packet_check, root, trial, root, [0, 1], True)
        (root/"instructions.bin").write_bytes(first)
        record(packet_check, root, trial, root, [0, 1], True)
        (root/"run/instructions.bin").write_bytes(first+first)
        record(packet_check, root, trial, root, [0], False)

        record(instrument, b"uint64_t read_mem(uint64_t address) { return 0; }")
        real = root/"original"
        real.write_bytes(b"data")
        (root/"symlink").symlink_to(real)
        record(pinned, root/"symlink", 20, digest(b"data"))
        record(pinned, real, 20, digest(b"changed"))

    facts.append([cases("callers"), cases("tail")[-2:], cases("segments")])
    record(cases, "partial")
    print(run_checker(CHECKER, ["controls"], [encoded([facts, replies])]).decode(), end="")


def probe_object(work, model, gmp, trusted):
    if trusted:
        path = trusted.resolve(strict=True)
        check(pinned(path.with_name("armv9.c"), 512 << 20, digest(model)) == model,
              "wrong model next to object")
        (work/"armv9.o").write_bytes(read(path, 512 << 20, "bad local object"))
    else:
        (work/"armv9.c").write_bytes(model)
        compile_model(work, gmp)


def run_probe(work, model, raw, recent, runtime, gmp, trusted=None):
    """Run the independent C observer on Makoto's authenticated request stream."""
    source = pinned(HERE/"branch_trials"/"probe.c", 1 << 20,
                    "78c597a07a5324ecc14721396f0b788767d17a19b97d8e999b0b8558ac59ff2b")
    (work/"probe.c").write_bytes(source)
    (work/"kind.h").write_bytes(run_checker("reconciliation/branch_trials", ["enum"], [model]))
    probe_object(work, model, gmp, trusted)
    cmd = flags(gmp)+["-O2", "-DALIGNED="+str(int(recent)), "-o", "probe",
                      "probe.c", "armv9.o", *sorted(k for k in runtime if k.endswith(".c")),
                      "-L", str(gmp.resolve()/"lib"), "-lgmp", "-lz"]
    subprocess.run(cmd, check=True, cwd=work)
    observed = json.loads(subprocess.check_output([work/"probe"], input=raw, cwd=work))
    run_checker("reconciliation/branch_trials", ["current" if recent else "snapshot"], [encoded(observed)])
    return dict(observed=observed, model=digest(model), runtime=runtime, requests=digest(raw),
                trusted_object=bool(trusted), object=digest((work/"armv9.o").read_bytes()),
                probe=digest(source), adapter=digest((work/"vector_sail.c").read_bytes()))


def profile_trial(args, work, model, runtime):
    package = "reconciliation/branch_trials"
    mode = "snapshot" if args.old else "current"
    files = {k:pinned(args.runtime/k,1<<20,pin) for k,pin in runtime.items()}
    run_checker(package, ["profile-runtime"], [files["sail.c"]])
    files["kind.h"] = run_checker(package, ["profile-header"], [model])
    files["arm_snapshot.h"] = sail.header(model).encode()
    for name in ("vector_sail.c","branch_profile_probe.c"):
        files[name] = read(HERE/name,1<<20,"missing "+name)
    inputs = dict(model=digest(model), sources={k:digest(v) for k,v in files.items()})
    if args.check_report:
        raw = read(args.check_report,1<<20,"bad report")
        run_checker(package, ["profile-"+mode], [encoded(inputs),raw])
        return json.loads(raw)
    for name,data in files.items():
        (work/name).write_bytes(data)
    probe_object(work, model, args.gmp, args.trusted_object)
    cmd = flags(args.gmp)+["-O2","-o","profile-probe","branch_profile_probe.c","armv9.o",
        *sorted(k for k in runtime if k.endswith(".c")), "-L",str(args.gmp.resolve()/"lib"),"-lgmp","-lz"]
    subprocess.run(cmd, check=True, cwd=work)
    raw = subprocess.check_output([work/"profile-probe"], cwd=work)
    out = json.loads(run_checker(package, ["observed-"+mode], [raw]))
    return dict(inputs, observed=out, trusted_object=bool(args.trusted_object),
                object=digest((work/"armv9.o").read_bytes()))


def probe_cli():
    parser = argparse.ArgumentParser(description="Check branch entry steps or the disabled profiling path.")
    task = parser.add_mutually_exclusive_group(required=True)
    task.add_argument("--branch-probe", action="store_true")
    task.add_argument("--branch-profile", action="store_true")
    for name in ("bundle","model","runtime","gmp","trusted-object"):
        parser.add_argument("--"+name, required=name in ("model","runtime"), type=Path)
    parser.add_argument("--old", action="store_true", help="read the compressed baseline snapshot")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--check-report", type=Path)
    args = parser.parse_args()
    if args.out and (args.out.exists() or not args.gmp):
        parser.error("provide --gmp and a new report path")
    if args.check_report and args.trusted_object:
        parser.error("object reuse only applies to a fresh run")
    if args.branch_probe and (not args.bundle or not args.out):
        parser.error("--branch-probe requires --bundle and --out")
    if args.branch_profile and args.bundle:
        parser.error("--bundle belongs to --branch-probe")
    runtime = sail.LIB if args.old else NEW_RUNTIME
    if args.branch_profile:
        model = load_model(args.model, not args.old)
        with TemporaryDirectory(prefix="profile-probe-") as tmp:
            report = profile_trial(args, Path(tmp).resolve(), model, runtime)
        if args.out:
            split.write(args.out, report)
        print("Checked" if args.check_report else "Observed", report["observed"])
        return
    if __package__:
        from . import branch_helpers
    else:
        import branch_helpers
    _, full, requests = branch_helpers.inputs(args.bundle)
    raw = branch_helpers.trials("requests", requests, full["SailPiece00"].encode())
    model = load_model(args.model, not args.old)
    with TemporaryDirectory(prefix="branch-probe-") as tmp:
        work = Path(tmp).resolve()
        for name, pin in runtime.items():
            (work/name).write_bytes(pinned(args.runtime/name, 1 << 20, pin))
        (work/"arm_snapshot.h").write_text(sail.header(model))
        (work/"vector_sail.c").write_bytes((HERE/"vector_sail.c").read_bytes())
        report = run_probe(work, model, raw, not args.old, runtime, args.gmp, args.trusted_object)
    split.write(args.out, report)
    print(report["model"], report["observed"])


def observe_continuous(evidence, root, work, mode):
    """Supply the existing Unicorn and packet observations to retail_views."""
    machine = evidence/"niuepay-machine"
    original = machine/"continuous"
    trial = split.propose(evidence)
    prior = reference(trial, original)
    if mode == "measured":
        print("Starting integrated continuous run", flush=True)
        execute(work/"input/sail-steps", trial, root/"run", "continuous", 1)
    stats = verify(trial, prior, original, machine/"retail-steps", root/"run", "continuous", True)
    split.write(work/"versions", versions(True))
    split.write(work/"stats", stats)


def main():
    if sys.argv[1:2] == ["--observe-continuous"]:
        check(len(sys.argv) == 6 and sys.argv[5] in ("measured", "saved"), "bad observation request")
        return observe_continuous(*map(Path, sys.argv[2:5]), sys.argv[5])
    if "--branch-probe" in sys.argv[1:] or "--branch-profile" in sys.argv[1:]:
        probe_cli()
        return
    if sys.argv[1:2] == ["--compare"]:
        compare_recordings()
        return
    if sys.argv[1:] == ["--controls"]:
        observe()
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--mode", choices=("callers", "tail", "segments", "continuous"), required=True)
    parser.add_argument("--profile", choices=("snapshot", "regenerated"), required=True)
    parser.add_argument("--jobs", type=int, default=1, help="parallel independent segments")
    output = parser.add_mutually_exclusive_group(required=True)
    output.add_argument("--archive", type=Path, help="check an existing recording as data only")
    output.add_argument("--out", type=Path, help="new recording directory")
    parser.add_argument("--model", type=Path, help="armv9.c.gz for snapshot, plain armv9.c for regenerated")
    parser.add_argument("--runtime", type=Path, help="matching Sail library directory")
    parser.add_argument("--gmp", type=Path, help="GMP installation prefix")
    args = parser.parse_args()
    recent = args.profile == "regenerated"
    supplied = (args.model, args.runtime, args.gmp)
    if args.archive and any(supplied):
        parser.error("archive mode takes no build inputs")
    if args.out and not all(supplied):
        parser.error("a fresh run requires --model --runtime --gmp")
    if args.out and args.out.exists():
        parser.error("--out must be a new directory")
    if args.jobs < 1 or (args.mode == "continuous" and args.jobs != 1):
        parser.error("use positive --jobs for segmented runs and one for continuous")
    machine = args.evidence/"niuepay-machine"
    original = machine/"continuous"
    print("Replaying schedule, source ledger, Unicorn and pinned reference", flush=True)
    trial = split.propose(args.evidence)
    prior = reference(trial, original)
    if args.out:
        args.out.mkdir()
        measure(trial, args, recent)
    report = versions(recent) | verify(trial, prior, original, machine/"retail-steps",
                                       (args.out or args.archive)/"run", args.mode, recent)
    if args.out:
        split.write(args.out/"report.json", report)
    else:
        saved = read(args.archive/"report.json", 1 << 20, "invalid report")
        expected = json.dumps(report, sort_keys=True, indent=2, allow_nan=False)+"\n"
        check(saved == expected.encode(), "unexpected recorded result")
    print("Recording consistency only." if args.archive else "Fresh native execution.")
    starts = len(report["observations"])
    print(f"Checked {report['steps']:,} steps in {starts} independently initialized "
          f"{'run' if starts == 1 else 'runs'}. Last kind {report['observations'][-1]['final']}.")
    print(f"Matched {report['packet_bytes']:,} bytes of original instruction records.")


if __name__ == "__main__":
    main()
