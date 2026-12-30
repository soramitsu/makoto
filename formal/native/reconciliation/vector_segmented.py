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
    from . import arm, vector_sail as sail, vector_segments as seg
    from . import qualify_collected as grouped
else:
    import arm
    import vector_sail as sail
    import vector_segments as seg
    import qualify_collected as grouped

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

check, read = sail.check, sail.read
DATA_DIGEST = "9fc2ce78931ad7923ccb0547744fbd9a32c2e8fb7193d19116cae1b7be875b18"
SEGMENTS = "reconciliation/segment_replay"
MODULES = HERE/"segment_replay/modules.json"
SEGMENT_PRINTS = json.loads(MODULES.read_bytes())
N = 33
LIMIT = 2_000_000
SIZES = {"out": 4_000_000, "pc.bin": 4*LIMIT, "memory.bin": 4_000_000}


def digest(data):
    return sha256(data).hexdigest()


def write(path, row):
    with path.open("x") as stream:
        json.dump(row, stream, sort_keys=True, indent=2, allow_nan=False)
        stream.write("\n")


def instrument(runtime):
    """Authenticate the runtime and instrument its byte primitives in Makoto."""
    return run_checker("reconciliation/step_controls", ["segmented"], [runtime])


def prepare(work, snapshot, runtime, *, continuous=False):
    sail.prepare(snapshot, runtime, work)
    (work/"vector_trace.h").write_bytes((HERE/"vector_trace.h").read_bytes())
    rts = work/"rts.c"
    rts.write_bytes(instrument(rts.read_bytes()))
    if continuous:
        (work/"vector_continuous.h").write_bytes((HERE/"vector_continuous.h").read_bytes())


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
        return run_checker(SEGMENTS, ["request", str(i)],
                           [seg.bank(r)+sail.pack(stop), addresses, b"".join(data for _, data in spans)])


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
    actual = sail.pack(count, before.registers["pc"])+seg.bank(got.registers)+got.stack+got.result
    expected = seg.bank(want.registers)+want.stack+want.result
    run_checker(SEGMENTS, ["boundary", str(i)], [encoded(step), actual, expected, pcs, trial.pcs[i]])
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


def ordered(value):
    return json.dumps(value, allow_nan=False, separators=(",", ":")).encode()


def verify(trial, archive):
    """Check the individual responses, then join the visible state and PC stream in order."""
    records, pcs = [], bytearray()
    for i in range(N):
        out, pc, mem = read_segment(archive/str(i))
        records.append(validate(trial, i, out, pc, mem))
        pcs.extend(pc)
    plan = trial.plan
    observation = dict(images=trial.images, seed=plan["seed"], steps=plan["steps"], sha256=plan["sha256"],
                       prefix_count=len(trial.prefixes), ledger=trial.prefixes[-1].hex() if trial.prefixes else "",
                       result=trial.states[-1].result.hex(), column_bytes=sum(map(len, trial.columns)),
                       segments=records)
    return json.loads(run_checker(SEGMENTS, ["join"], [ordered(observation), pcs]))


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


PACKETS = "reconciliation/sail_packets"
STEPS = 20_069_979
ADAPTER = json.loads((HERE/"sail_packets/adapter.json").read_bytes())
CONTINUOUS_PRINTS = json.loads((HERE/"sail_packets/continuous.json").read_bytes())


def boot_inputs(live, columns):
    layout = sail.pack(len(live), len(columns), *(n for addr, data in live for n in (addr, len(data))),
                       *map(len, columns))
    return layout, b"".join([*(data for _, data in live), *columns])


def boot_image(live, columns):
    pair = run_checker(PACKETS, ["boot-data"], boot_inputs(live, columns))
    check(len(pair) >= 6016, "wrong boot image")
    return pair[:1024]+pair[1824:], pair[1024:]


def stop_projection(plan):
    return sail.pack(*(x for part in plan["segments"] for x in (part["steps"], part["stop"])))


def check_stops(plan, raw):
    run_checker(PACKETS, ["stops"], [stop_projection(plan), raw])


def execute_continuous(prog, folder, request):
    folder.mkdir()
    for i in range(N):
        (folder/str(i)).mkdir()
    with (folder/"control.bin").open("xb") as out, (folder/"steps.log").open("xb") as progress:
        subprocess.run([prog.resolve()], input=request, stdout=out, stderr=progress,
                       cwd=folder, check=True)


def verify_continuous(trial, folder, edit=0):
    inputs = [*boot_inputs(trial.live, trial.columns), stop_projection(trial.plan)]
    metadata = run_checker(PACKETS, ["replay"], inputs, trailing=[folder, str(edit)])
    segments = ordered(verify(trial, folder))
    return json.loads(run_checker(PACKETS, ["attach"], [segments, metadata]))


def register_record(file):
    return json.loads(run_checker(PACKETS, ["register-record", file], []))


def register_audit(snapshot, source, image, segments):
    with TemporaryDirectory() as tmp:
        out = Path(tmp)/"registers"
        subprocess.run(["sh", HERE/"vector_hidden.sh", "--snapshot", snapshot, "--sail", source,
                        "--image", image, "--segments", segments, "--output", out],
                       check=True, stdout=subprocess.DEVNULL)
        report = json.loads((out/"registers.json").read_bytes())
    # The continuous archive binds support.json and both Lean modules separately.
    del report["lean_sha256"], report["graph_sha256"]
    return report


def continuous_sources(plan, support):
    data = encoded(support)
    run_checker(PACKETS, ["binding"], [encoded(plan), data])
    source = "reconciliation/hidden_sources"
    modules = []
    for mode in ("registers", "graph"):
        columns = run_checker(source, [mode], [data])
        modules.append(run_checker("reconciliation/hidden_graph", [mode], [columns]))
    run_checker(source, ["archived"], [data, *modules])
    extra = run_checker(PACKETS, ["sources", HERE, HERE/"sail_packets/continuous.json"],
                        [encoded(plan), data, *modules])
    return {k: v.encode() for k, v in json.loads(extra).items()}


def continuous_mode(snapshot, runtime, gmp, archive, sail_source):
    flags = list(map(bool, (snapshot, runtime, gmp, archive, sail_source)))
    return run_checker(PACKETS, ["execution"], [encoded(flags)]).decode()


def continuous_controls():
    results = {}
    for kind, var in (("basic", None), ("transport", "MAKOTO_TEST_SAIL_ADAPTER"),
                      ("archive", "MAKOTO_SAIL_RUN")):
        selected = os.getenv(var) if var else None
        if var and not selected:
            continue
        cases = json.loads(run_checker(PACKETS, ["requests", kind], []))
        rows = []
        if kind == "transport":
            adapter = Path(selected).resolve(strict=True)
            for packet in cases:
                with TemporaryDirectory() as tmp:
                    run = subprocess.run([adapter], cwd=tmp, input=bytes.fromhex(packet),
                                         capture_output=True, timeout=120)
                    rows.append([run.returncode, bool(run.stdout), any(Path(tmp).iterdir()), run.stderr.decode()])
        elif kind == "archive":
            trial = propose(HERE.parents[2]/"target/services-02")
            folder = Path(selected)
            result = verify_continuous(trial, folder)
            rows.append([result["checkpoints"], result["pc_sha256"], result["controls"]["samples"]])
            rows.extend(_observed(verify_continuous, trial, folder, i) for i in range(1, len(cases)+1))
        else:
            rows.extend(_observed(continuous_mode, s, r, None, a, None) for s, r, a in cases)
            with TemporaryDirectory() as tmp:
                folder = Path(tmp)
                (folder/"opening.bin").write_bytes(b"")
                trial = SimpleNamespace(live=[(1, b"x")]*3, columns=(b"x",)*8, plan={"segments": []})
                rows.append(_observed(verify_continuous, trial, folder))
        results[kind] = json.loads(run_checker(PACKETS, ["check", kind], [encoded(rows)]))
    return results


def proof_inputs(evidence, trial, support=None):
    sources = grouped.grouped_material(evidence, sources=True)
    projection = render_checkpoints(trial.plan, trial.states)
    extra = run_checker(SEGMENTS, ["sources", HERE, MODULES], [projection])
    sources.update({name: text.encode() for name, text in json.loads(extra).items()})
    prints = {**grouped.GROUPED_PRINTS, **SEGMENT_PRINTS}
    check_records(sources["RetailPrefixes"], trial.plan["prefixes"])
    if support is not None:
        sources.update(continuous_sources(trial.plan, support))
        prints.update(CONTINUOUS_PRINTS)
    check(list(prints) == list(sources), "incomplete proof inventory")
    return sources, prints


def prove(evidence, trial, out, lean_bin, support=None):
    sources, prints = proof_inputs(evidence, trial, support)
    out.mkdir()
    version, modules = arm.prove_projection(sources, out, lean_bin, prints=prints)
    if support is not None:
        check(list(modules) == list(prints), "missing continuous proof")
    return dict(version=version, modules=modules, reports=sum(len(m["theorems"]) for m in modules.values()))


def report(output, result, mode, source, lean):
    meta = ordered(dict(mode=mode, source=source))
    outputs = run_checker(SEGMENTS, ["report"], [meta, (output/"schedule.json").read_bytes(),
                                               ordered(result), ordered(lean)]).split(b"\0")
    check(len(outputs) == 4, "wrong segment reports")
    for name, data in zip(("lean.json", "checked.json", "summary.json"), outputs[:3], strict=True):
        with (output/name).open("xb") as stream:
            stream.write(data)
    return json.loads(outputs[-1])


def qualify(evidence, output, snapshot, runtime, gmp, jobs, archive, lean_bin, sail_source=None):
    check(1 <= jobs <= 16, "use between one and sixteen model workers")
    if sail_source is not None:
        mode = continuous_mode(snapshot, runtime, gmp, archive, sail_source)
    else:
        flags = [bool(snapshot), bool(runtime), bool(gmp), archive is not None]
        mode = run_checker(SEGMENTS, ["execution"], [encoded(flags)]).decode()
    output.mkdir()
    source = grouped.grouped_material(evidence)
    trial = propose(evidence)
    write(output/"schedule.json", trial.plan)
    if sail_source is not None:
        if archive is None:
            archive = output/"run"
            with TemporaryDirectory(prefix="sail-whole-") as tmp:
                work = Path(tmp)
                prepare(work, snapshot, runtime, continuous=True)
                prog = sail.build(work, gmp, continuous=True)
                request, _ = boot_image(trial.live, trial.columns)
                execute_continuous(prog, archive, request)
        result = verify_continuous(trial, archive)
        support = register_audit(snapshot, sail_source, evidence/"niuepay-vector/chain/measure", archive)
        write(output/"support.json", support)
        lean = prove(evidence, trial, output/"lean", lean_bin, support)
        result["registers"] = register_record(output/"support.json")
        return report(output, result, mode, source, lean)
    lean = prove(evidence, trial, output/"lean", lean_bin)
    if archive is not None:
        result = verify(trial, archive)
    else:
        with TemporaryDirectory(prefix="sail-segments-") as tmp:
            work = Path(tmp)
            prepare(work, snapshot, runtime)
            prog = sail.build(work, gmp, trace=True)
            result = execute(trial, output, prog, jobs)
    return report(output, result, mode, source, lean)


def seed_observations(folder, evidence, output, snapshot=None, sail_source=None, archive=None):
    """Export fresh grouped, Unicorn and optional model observations to the seed checker."""
    support = None
    if archive is not None:
        trial = propose(evidence)
        checked = verify_continuous(trial, archive)
        support = register_audit(snapshot, sail_source, evidence/"niuepay-vector/chain/measure", archive)
        write(output/"support.json", support)
        checked["registers"] = register_record(output/"support.json")
        write(output/"checked.json", checked)
        (folder/"image").write_bytes(trial.live[2][1])
        (folder/"request").write_bytes(boot_image(trial.live, trial.columns)[0])
    write(folder/"source", grouped.grouped_material(evidence))
    if archive is None:
        trial = propose(evidence)
    write(folder/"plan", trial.plan)
    write(folder/"images", trial.images)
    for i, column in enumerate(trial.columns):
        (folder/f"c{i}").write_bytes(column)
    sources, _ = proof_inputs(evidence, trial, support)
    (folder/"base").write_bytes(ordered({k: data.decode() for k, data in sources.items()}))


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
    if sys.argv[1:2] == ["--seed-observe"] and len(sys.argv) in (5, 8):
        seed_observations(*map(Path, sys.argv[2:]))
        sys.exit(0)
    continuous = sys.argv[1:2] == ["--continuous"]
    if continuous:
        del sys.argv[1]
        if sys.argv[1:] == ["--controls"]:
            print(json.dumps(continuous_controls(), indent=2))
            sys.exit(0)
    if not continuous and "--controls" in sys.argv[1:]:
        _controls()
        sys.exit(0)
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("evidence", "output", "snapshot", "runtime", "gmp", "archive"):
        parser.add_argument("--"+key, type=Path, required=key in ("evidence", "output") or
                            (continuous and key == "snapshot"))
    parser.add_argument("--lean-bin", type=Path, required=True)
    if continuous:
        parser.add_argument("--sail-source", type=Path, required=True)
        parser.set_defaults(jobs=1)
    else:
        parser.add_argument("--jobs", type=int, default=1)
    print(json.dumps(qualify(**vars(parser.parse_args())), indent=2))
