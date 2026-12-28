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
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from struct import unpack_from
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import vector_sail as sail, vector_segments as seg, vector_footprint as footprint
    from . import vector_schedule as schedule, vector_verify
else:
    import vector_sail as sail
    import vector_segments as seg
    import vector_footprint as footprint
    import vector_schedule as schedule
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
    """Add read-only observations at the pinned C runtime byte primitives."""
    check(digest(runtime) == sail.LIB["rts.c"], "changed Sail runtime")
    source = runtime.decode()
    for sig, writing in (("uint64_t read_mem(uint64_t address)", "false"),
                         ("void write_mem(uint64_t address, uint64_t byte)", "true")):
        key = sig+"\n{"
        check(source.count(key) == 1, "different Sail byte primitive")
        source = source.replace(key, key+"\n  extern void trace_access(uint64_t, bool);\n"
                                f"  trace_access(address, {writing});")
    return source.encode()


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
    observer: footprint.Observer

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
    pcs = []
    plan = schedule.audit(data, columns=columns, observe=lambda _, b: pcs.append(b))
    check(plan["prefixes"] == [p.hex() for p in prefixes] and
          plan["image_sha256"] == images[0] and plan["base"] == seg.BASE and
          len(plan["segments"]) == len(pcs) == N, "wrong schedule")
    observer = footprint.Observer()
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


def response(payload, spans):
    check(len(payload) == 800+sum(len(b) for _, b in spans), "wrong state packet size")
    marker, count, pc = unpack_from("<3Q", payload)
    check(marker == 0x5341494c and 0 < count <= LIMIT, "wrong state packet")
    regs = dict(zip(sail.SCALAR, unpack_from("<33Q", payload, 24), strict=True))
    check(not regs["nzcv"] & ~0xf0000000, "malformed NZCV")
    off = 24+8*len(sail.SCALAR)
    for q in sail.Q:
        regs[q] = int.from_bytes(payload[off:off+16], "little")
        off += 16
    regs["pc"] = pc
    memory = []
    for i, (_, original) in enumerate(spans):
        cell = payload[off:off+len(original)]
        if i < 2:
            memory.append(cell)
        else:
            check(cell == original, f"changed object {i}")
        off += len(original)
    check(off == len(payload), "trailing Sail data")
    return count, seg.State(regs, *memory)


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
    observed = trial.observer.records[i]
    footprint.contract(i, observed, trial.columns[0])
    accesses = footprint.compare(memory, observed, pcs, index=i, image=trial.live[2][1])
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
    columns = [item["memory"]["objects"][k] for item in parts[1::2] for k in footprint.OBJECTS[5:]]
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("evidence", "output", "snapshot", "runtime", "gmp", "archive"):
        parser.add_argument("--"+key, type=Path, required=key in ("evidence", "output"))
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    print(json.dumps(qualify(**vars(parser.parse_args())), indent=2))
