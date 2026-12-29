#!/usr/bin/env python3
"""Verify all instructions on the retail success path in 33 Sail executions.

Each segment starts from a proposed visible state. Compare every boundary
byte and all registers, independently reconstruct every PC, and compare the
Sail runtime's byte counts and footprints with Unicorn. A fresh replay builds
the model and never executes an archived file. Reading an archive alone
checks its consistency, not that the recorded model execution occurred.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from hashlib import sha256
import json
import os
from pathlib import Path
from struct import pack, unpack
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

if __package__:
    from . import vector_sail as sail, vector_segments as seg
    from . import vector_verify
else:
    import vector_sail as sail
    import vector_segments as seg
    import vector_verify

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

check, read = sail.check, sail.read
DATA_DIGEST = "9fc2ce78931ad7923ccb0547744fbd9a32c2e8fb7193d19116cae1b7be875b18"
SEGMENT_PRINTS = {
    "SegmentReplay": ("SegmentReplay", "runAdd fault transfer visibleStep progress execute "
                      "checkpoint frame replay reject hiddenState"),
    "SegmentRetailData": ("SegmentRetailData", ""),
    "SegmentRetail": ("SegmentRetail", "layout counts aligned framed position published retail"),
}
N = 33
LIMIT = 2_000_000
SIZES = {"out": 4_000_000, "pc.bin": 4*LIMIT, "memory.bin": 4_000_000}
JOINS = {
    "RetailResult": "valid headroom noRefusal source encoding retail",
    "RetailColumns": ("layout checkpoints supplied region separate header backing unique "
                      "immutable ledgers reached chain retail"),
    "RetailPrefixes": "endpoints snapshots split exactPrefix committed batch every retail",
}


def digest(data):
    return sha256(data).hexdigest()


def write(path, row):
    with path.open("x") as stream:
        json.dump(row, stream, sort_keys=True, indent=2, allow_nan=False)
        stream.write("\n")


def instrument(runtime):
    """Authenticate the runtime and instrument its byte primitives in Makoto."""
    return run_checker("reconciliation/step_controls", ["segmented"], [runtime])


def prepare(work, snapshot, runtime):
    sail.prepare(snapshot, runtime, work)
    (work/"vector_trace.h").write_bytes((HERE/"vector_trace.h").read_bytes())
    rts = work/"rts.c"
    rts.write_bytes(instrument(rts.read_bytes()))


@dataclass
class Trial:
    images: list
    live: list
    columns: tuple
    prefixes: list
    states: list
    plan: dict
    pcs: list
    observer: seg.Observer

    def spans(self, i):
        return seg.install(i, self.states[i], self.live, self.columns)

    def request(self, i):
        r = self.states[i].registers
        stop = self.states[i+1].registers["pc"]
        spans = self.spans(i)
        addresses = b"".join(sail.pack(p, len(b)) for p, b in spans)
        return b"".join((sail.pack(r["pc"], stop, LIMIT if i % 2 else 1024, len(spans), len(spans)),
                         sail.pack(*(r[k] for k in sail.SCALAR)),
                         *(r[k].to_bytes(16, "little") for k in sail.Q),
                         addresses, addresses, *(b for p, b in spans), sail.pack(0)))


def propose(evidence):
    check(sys.byteorder == "little", "little-endian host required")
    images, _, data = sail.inputs(evidence, "chain")
    live, columns, prefixes = seg.fixtures(data)
    sizes = (1, 8, 8, 8, 8, 8, 8, 1)
    check(len(columns) == 8 and all(type(col) is bytes and len(col) == width*1_000_000
                                   for col, width in zip(columns, sizes, strict=True)), "different retail input")
    raw = run_checker("reconciliation/retail_schedule", ["raw-input"], [data, b"".join(columns)])
    report, _, offsets = raw.partition(b"\n")
    plan, pcs, pos = json.loads(report), [], 0
    for phase in plan["segments"]:
        end = pos + 4*phase["steps"]
        check(end <= len(offsets), "short trace")
        pcs.append(offsets[pos:end])
        pos = end
    check(pos == len(offsets), "trailing trace")
    check(plan["prefixes"] == [p.hex() for p in prefixes] and
          plan["image_sha256"] == images[0] and plan["base"] == seg.BASE and
          len(plan["segments"]) == len(pcs) == N, "wrong schedule")
    observer = seg.Observer()
    states = seg.candidates(live, columns, prefixes, observer)
    check(len(states) == N+1 and len(observer.records) == N and states[0] == seg.opening(),
          "incomplete retail candidates")
    return Trial(images, live, columns, prefixes, states, plan, pcs, observer)


def run(prog, folder, request):
    folder.mkdir()
    # The fresh child receives one invocation and an end marker. It owns
    # the trace files until it exits. Image bytes are never host code.
    with (folder/"out").open("xb") as out:
        subprocess.run([prog], input=request, stdout=out, check=True, cwd=folder)


FOOTPRINT = "reconciliation/memory_footprint"
COLUMNS = ("kind", "scheduled", "collected", "waived", "payments", "assessed_count", "assessed_fee", "flags")


def response(payload, spans):
    """Decode the native checker result in the register order of the C adapter."""
    sizes = [len(data) for _, data in spans]
    initial = pack(f"<{1+len(spans)}Q", len(spans), *sizes)+b"".join(data for _, data in spans)
    fields, stack, result = json.loads(run_checker(FOOTPRINT, ["response"], [payload, initial]))
    registers = dict(zip(["pc"]+sail.SCALAR+sail.Q, fields[1:], strict=True))
    return fields[0], seg.State(registers, bytes.fromhex(stack), bytes.fromhex(result))


def _observation(index, observed):
    counts, masks = observed
    check(0 <= index <= 32 and len(counts) == len(masks), "wrong footprint shape")
    rows = b"".join(pack("<QQQ", read, write, len(mask))
                    for (read, write), mask in zip(counts, masks, strict=True))
    return pack("<QQ", index, len(counts))+rows+b"".join(masks)


def validate(trial, i, out, pcs, memory):
    before, want = trial.states[i:i+2]
    step = trial.plan["segments"][i]
    count, got = response(out, trial.spans(i))
    check(count == step["steps"] and before.registers["pc"] == step["start"]
          and got.registers["pc"] == step["stop"], f"wrong execution extent {i}")
    check(len(pcs) == 4*count and pcs == trial.pcs[i] and digest(pcs) == step["sha256"],
          f"wrong PC sequence {i}")
    check(got.registers == want.registers, f"register mismatch {i}")
    check(got.stack == want.stack and got.result == want.result, f"memory mismatch {i}")
    seg.post(i, before, got, trial.prefixes)
    observed = _observation(i, trial.observer.records[i])
    run_checker(FOOTPRINT, ["contract"], [observed, trial.columns[0]])
    accesses = json.loads(run_checker(FOOTPRINT, ["compare"], [observed, trial.live[2][1], pcs, memory]))
    return dict(index=i, trace=step, entry=before.identity(), exit=got.identity(),
                request_sha256=digest(trial.request(i)), response_sha256=digest(out), memory=accesses)


def read_segment(folder):
    def get(name):
        return read(folder/name, SIZES[name], f"invalid segment {folder.name} {name}")
    return get("out"), get("pc.bin"), get("memory.bin")


def verify(trial, archive):
    """Regenerate input packets and compare all returned bytes before hashing."""
    steps, entire, parts = 0, sha256(), []
    for i in range(N):
        out, pc, mem = read_segment(archive/str(i))
        item = validate(trial, i, out, pc, mem)
        if i:
            check(item["entry"] == parts[-1]["exit"], "disconnected segments")
        steps += item["trace"]["steps"]
        entire.update(pc)
        parts.append(item)
    check(steps == trial.plan["steps"] and entire.hexdigest() == trial.plan["sha256"],
          "wrong complete trace")
    groups = sum(item["trace"].get("groups", 0) for item in parts)
    tail = sum(item["trace"].get("suffix", 0) for item in parts)
    check(groups*256+tail == seg.ce.ROWS and len(trial.prefixes) == 17, "wrong receipt partition")
    objects = [o for item in parts for o in item["memory"]["objects"].values()]
    columns = [item["memory"]["objects"][k] for item in parts[1::2] for k in COLUMNS]
    check(all(o["writes"] == 0 for o in columns) and
          parts[-1]["memory"]["objects"]["result"]["written_extent"] == 96,
          "wrong publication or column writes")
    return dict(images=trial.images, seed=trial.plan["seed"], rows=seg.ce.ROWS, model=sail.MODEL,
                snapshot=sail.SNAPSHOT, runtime=sail.RUNTIME, checkpoints=N+1, groups=groups,
                scalar_rows=tail, steps=steps, pc_sha256=entire.hexdigest(), segments=parts,
                caller_steps=sum(it["trace"]["steps"] for it in parts[::2]),
                column_bytes=sum(map(len, trial.columns)),
                column_read_extent=sum(o["read_extent"] for o in columns),
                reads=sum(o["reads"] for o in objects), writes=sum(o["writes"] for o in objects),
                page_table_reads=sum(p["memory"]["page_table_reads"] for p in parts),
                ledger=trial.prefixes[-1].hex(), result=trial.states[-1].result.hex(),
                scope="separately initialized Sail segments with equal visible boundaries")


def execute(trial, output, prog, jobs):
    archive = output/"segments"
    archive.mkdir()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        # Run longer segments first. All state joins are checked in program order.
        def simulate(i):
            run(prog, archive/str(i), trial.request(i))
        list(pool.map(simulate, [*range(1, N, 2), *range(0, N, 2)]))
    return verify(trial, archive)


def encoded_state(state):
    # Retain exact Python types across the JSON boundary.
    regs = state.registers
    check(type(regs) is dict and all(type(k) is str for k in regs), "incomplete retail register file")
    check(all(type(v) is int for v in regs.values()), "out-of-range retail register")
    check(type(state.stack) is bytes and type(state.result) is bytes, "wrong retail memory extent")
    return dict(registers=regs, stack=state.stack.hex(), result=state.result.hex())


def snapshot(state):
    return run_checker("reconciliation/segment_frames", ["snapshot"], [encoded(encoded_state(state))]).decode()


def render_checkpoints(plan, states):
    data = run_checker("reconciliation/segment_frames", ["render"],
                       [encoded(plan), encoded([encoded_state(s) for s in states])])
    check(digest(data) == DATA_DIGEST, "different retail projection")
    return data


def check_records(source, prefixes):
    answer = run_checker("reconciliation/segment_frames", ["records"], [source, encoded(prefixes)])
    check(answer == b"ok\n", "different retail prefix sums")


def proof_inputs(evidence, trial):
    sources = vector_verify.sources_for(evidence)
    for name in SEGMENT_PRINTS:
        sources[name] = (render_checkpoints(trial.plan, trial.states) if name == "SegmentRetailData"
                         else (HERE/(name+".lean")).read_bytes())
    prints = {**vector_verify.PRINTS, **SEGMENT_PRINTS}
    for name, targets in JOINS.items():
        sources[name] = (HERE/(name+".lean")).read_bytes()
        prints[name] = (name, targets)
    check_records(sources["RetailPrefixes"], trial.plan["prefixes"])
    check(list(prints) == list(sources), "incomplete proof inventory")
    return sources, prints


def prove(evidence, trial, out, lean_bin):
    sources, prints = proof_inputs(evidence, trial)
    out.mkdir()
    version, modules = vector_verify.residual_verify.prove(sources, out, lean_bin, prints=prints)
    return dict(version=version, modules=modules, reports=sum(len(m["theorems"]) for m in modules.values()))


def report(output, result, mode, source, lean):
    check(lean["modules"]["SegmentRetailData"]["sha256"] == DATA_DIGEST,
          "wrong checkpoint data")
    write(output/"lean.json", lean)
    write(output/"checked.json", result)
    summary = dict(mode=mode, source=source, lean=lean["version"], lean_reports=lean["reports"],
                   lean_modules=len(lean["modules"]), projection=DATA_DIGEST,
                   **{k: v for k, v in result.items() if k != "segments"})
    summary["files"] = {k: digest((output/k).read_bytes())
                        for k in ("schedule.json", "checked.json", "lean.json")}
    write(output/"summary.json", summary)
    return summary


def qualify(evidence, output, snapshot, runtime, gmp, jobs, archive, lean_bin):
    check(1 <= jobs <= 16, "use between one and sixteen model workers")
    if archive is None:
        check(snapshot and runtime and gmp, "fresh replay requires --snapshot --runtime --gmp")
    else:
        check(not (snapshot or runtime or gmp), "choose archive consistency or fresh Sail execution")
    output.mkdir()
    source = vector_verify.source(evidence)
    trial = propose(evidence)
    write(output/"schedule.json", trial.plan)
    lean = prove(evidence, trial, output/"lean", lean_bin)
    if archive is not None:
        result = verify(trial, archive)
        mode = "archive consistency"
    else:
        with TemporaryDirectory(prefix="sail-segments-") as tmp:
            work = Path(tmp)
            prepare(work, snapshot, runtime)
            prog = sail.build(work, gmp, trace=True)
            result = execute(trial, output, prog, jobs)
        mode = "fresh Sail replay"
    return report(output, result, mode, source, lean)


def _observed(f, *args):
    try:
        f(*args)
    except ValueError as error:
        return str(error)
    return ""


def _source_controls():
    """Exercise the real file reader, Python value boundary and Unicorn hooks."""
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)/"archive"
        folder.mkdir()
        for name in SIZES:
            (folder/name).write_bytes(name.encode())
        roles = [b.decode() for b in read_segment(folder)]
        (folder/"pc.bin").unlink()
        (folder/"pc.bin").symlink_to(folder/"out")
        errors = [_observed(read_segment, folder)]
    errors.extend([_observed(instrument, b"void write_mem(uint64_t address, uint64_t byte)\n{"),
                   _observed(qualify, None, None, Path("snapshot"), None, None, 1, Path("archive"), None),
                   _observed(qualify, None, None, None, None, None, 1, None, None)])
    first = seg.opening()
    for name, bad in (("x31", 0), ("q31", 1 << 128), ("x18", False),
                      ("sp", 1 << 64), ("nzcv", 1), ("pc", -1)):
        errors.append(_observed(snapshot, replace(first, registers={**first.registers, name: bad})))
    errors.append(_observed(snapshot, replace(first, result=first.result[1:])))
    errors.append(_observed(snapshot, replace(first, stack=first.stack+b"\0")))
    errors.append(_observed(render_checkpoints, {"segments": []}, [first]))
    ledger = pack("<12Q", *range(12))
    last = replace(first, registers={**first.registers, "pc": seg.ce.RETURN}, result=seg.publication(ledger))
    seg.post(32, first, last, [ledger]*17)
    errors.append(_observed(seg.post, 31, first, last, [ledger]*17))
    errors.append(_observed(seg.post, 32, first, replace(last, result=ledger), [ledger]*17))

    obs = seg.Observer()
    spans = [(seg.STACK, bytes(8)), (seg.ce.RESULT, bytes(96)), (seg.ce.CAPTURE, bytes(8)),
             (seg.ce.HEADER, bytes(192)), (seg.BASE, bytes(8))]
    stopped = []
    cpu = SimpleNamespace(emu_stop=lambda: stopped.append(True))
    read_mode, write_mode = seg.uc.UC_MEM_READ, seg.uc.UC_MEM_WRITE
    obs.begin(0, spans)
    obs.access(cpu, write_mode, seg.STACK+2, 3, 0, None)
    obs.access(cpu, read_mode, seg.STACK+4, 4, 0, None)
    obs.end()
    counts, masks = obs.records[0]
    obs.begin(1, spans+[(p, bytes(8)) for p in seg.ce.BASES])
    for p in seg.ce.BASES:
        obs.access(cpu, read_mode, p, 8, 0, None)
    obs.end()
    for mode, addr in ((read_mode, seg.STACK+1), (write_mode, seg.ce.CAPTURE), (write_mode, seg.ce.RESULT),
                       (read_mode, seg.BASE), (read_mode, seg.ce.HEADER-1)):
        obs.begin(2, spans)
        obs.access(cpu, mode, addr, 8, 0, None)
        errors.append(_observed(obs.end))
    values = [roles, snapshot(first), list(unpack("<12Q", last.result)), counts[0], masks[0].hex(),
              [mask.hex() for mask in obs.records[1][1][5:]], len(stopped)]
    return int(run_checker(FOOTPRINT, ["observations"], [encoded(values), encoded(errors)]))


def _archive_controls(evidence, archive):
    trial = propose(evidence)
    packet = read_segment(archive/"31")
    validate(trial, 31, *packet)
    files, prefix_offsets, register_names = json.loads(run_checker(FOOTPRINT, ["plan"], []))
    errors = []
    for index, edits in enumerate(files):
        for offset, mask in edits:
            changed = list(packet)
            raw = bytearray(changed[index])
            raw[offset] ^= mask
            changed[index] = bytes(raw)
            errors.append(_observed(validate, trial, 31, *changed))

    plan, states = trial.plan, trial.states
    prefixes = plan["prefixes"]
    proof = (HERE/"RetailPrefixes.lean").read_bytes()
    check_records(proof, prefixes)
    for offset in prefix_offsets:
        edited = bytearray.fromhex(prefixes[7])
        edited[offset] ^= 1
        errors.append(_observed(check_records, proof, [*prefixes[:7], edited.hex(), *prefixes[8:]]))
    render_checkpoints(plan, states)
    steps = [dict(s) for s in plan["segments"]]
    steps[0]["steps"] -= 1
    steps[1]["steps"] += 1
    errors.append(_observed(render_checkpoints, dict(plan, segments=steps), states))
    for key in register_names:
        regs = dict(states[1].registers)
        regs[key] ^= 1
        changed = [states[0], replace(states[1], registers=regs), *states[2:]]
        errors.append(_observed(render_checkpoints, plan, changed))
    return int(run_checker(FOOTPRINT, ["recorded"], [encoded(errors)]))


def _controls():
    parser = argparse.ArgumentParser(description="Observe source, frame and optional archive mutations")
    parser.add_argument("--controls", action="store_true", required=True)
    parser.add_argument("--evidence", type=Path, default=HERE.parents[2]/"target/services-02")
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    archive = args.archive or os.environ.get("MAKOTO_SAIL_SEGMENTS")
    result = dict(rejected=_source_controls())
    if archive:
        result["archive_rejected"] = _archive_controls(args.evidence, Path(archive))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    if "--controls" in sys.argv[1:]:
        _controls()
        sys.exit(0)
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("evidence", "output", "snapshot", "runtime", "gmp", "archive"):
        parser.add_argument("--"+key, type=Path, required=key in ("evidence", "output"))
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    print(json.dumps(qualify(**vars(parser.parse_args())), indent=2))
