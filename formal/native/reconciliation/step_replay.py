#!/usr/bin/env python3
"""Compare an independent Lean execution with the guarded single-boot Sail run.

Archive mode checks untrusted recordings. Only live mode executes Sail.
The archived model is never loaded or linked. The native replay is a
separate executable check, not a kernel reduction of the 20M-step run.
"""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import heap_certificate, path_evidence, retail_seed_audit, sail_heap, step_capture
else:
    import heap_certificate
    import path_evidence
    import retail_seed_audit
    import sail_heap
    import step_capture

continuous = step_capture.continuous
split = continuous.split
check, digest, write = continuous.check, continuous.digest, continuous.write
HERE = Path(__file__).resolve().parent
BOOT = "eeeacff2fd1bbebe83e5f15a0f6f00f34b95dbe00135defb48bd09dc9ad45dec"
LIMITS = {"opening.bin": 50542544, "steps.log": 4096, "control.bin": 712,
          "heap.bin": 64 << 20, "heap-counts.bin": 96, "instructions.bin": 2 << 30}
NATIVE = ("RetailDecode", "RetailDelta", "RetailBytes", "RetailBackend", "RetailRunner")
THEOREMS = {
    "OperationalStep": "beginReplay next append preserve writeOfChange controls",
    "OperationalMachine": "get set poke refinement",
    "OperationalEffects": "exactStep faithful actions fault steps bounded static direct independent",
    "OperationalStorage": "target primitive mediated safe stale heapChange isolated tickBytes scriptBytes cycleBytes changed",
    "OperationalNormal": "events trapped sourced accepted rejected runStep decoder controls",
    "OperationalRetail": "physical record evidence transfer mediated counters reference alternate publication",
    "OperationalGuard": ("byte accesses domain aligned acceptance permission row coverage guardedStep "
                         "rejected pinned preflight abort sourced blocked mismatch accepted successor "
                         "preflightWrites reference publication independent controls"),
    "OperationalHeap": ("one append primitive replay step rootStep origin rooted supported certified "
                        "reuse frame recorded controls"),
    "RetailImmediates": "moves preserve testByte",
    "RetailDelta": "covers absent exactChanges extent register",
    "RetailBytes": "byteSet stores",
    "RetailBackend": "",
    "RetailISA": "commit consistent frame",
    "RetailPublication": ("proposal trace step injective decoded failed word fetch data mapped execution "
                          "publication independent"),
    "OperationalTrace": "data guardedData step many equivalent independent retail",
    "RetailRefinement": ("projection single ordered memory slots fetch loadEq decoded updatedAt rendered "
                         "validCommit permit advanceSound recorded publication"),
    "RetailRunner": "",
    "RetailPacket": ("delta changed distinct sound exact complete progress coverage advanceRun valid "
                     "instruction reference publication independent"),
    "RetailTransfer": "empty transfer bound access header packet",
    "RetailCoalescing": "geometry entry single ordered step confined unit block coalesced execution",
    "RetailStart": "checked ready mapped run publication",
    "RetailWalk": "next interval chain accepted packets arrival publishedByte",
    "RetailWire": "vector recover snapshotSound",
    "RetailSchedule": ("boundary length cut pieces layout stored accessed ordered bases preserve reached "
                       "location addresses append chain replayed limits streamEq schedule checkpoints evidence"),
    "RetailEnd": "profile evidence data arrival trace result",
}


@contextmanager
def directory(path, parent=None):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY | os.O_NONBLOCK,
                 dir_fd=parent)
    try:
        yield fd
    finally:
        os.close(fd)


def copy_record(parent, name, limit, dest):
    """Snapshot large files once, rejecting special files, races and links."""
    initial = os.stat(name, dir_fd=parent, follow_symlinks=False)
    check(stat.S_ISREG(initial.st_mode) and 0 < initial.st_size <= limit, "invalid "+name)
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_NOCTTY
    identity = sha256()
    with os.fdopen(os.open(name, flags, dir_fd=parent), "rb") as src, dest.open("xb") as out:
        def stable():
            now = os.fstat(src.fileno())
            check(os.path.samestat(initial, now) and stat.S_ISREG(now.st_mode)
                  and initial.st_size == now.st_size and initial.st_mtime_ns == now.st_mtime_ns
                  and initial.st_ctime_ns == now.st_ctime_ns, "changed "+name)
        stable()
        remaining = initial.st_size
        while remaining:
            block = src.read(min(remaining, 4 << 20))
            check(block, "short "+name)
            identity.update(block)
            out.write(block)
            remaining -= len(block)
        check(not src.read(1), "trailing "+name)
        stable()
    return {"bytes": initial.st_size, "sha256": identity.hexdigest()}


def freeze(run, out):
    """Never pass an archive filename to the native checker."""
    out.mkdir(mode=0o700)
    parts = [str(i) for i in range(split.N)]
    records = {}
    with directory(run) as root:
        path_evidence.inventory(root, set(parts) | LIMITS.keys())
        for name, size in LIMITS.items():
            records[name] = copy_record(root, name, size, out/name)
        for part in parts:
            (out/part).mkdir()
            with directory(part, root) as fd:
                path_evidence.inventory(fd, set(split.SIZES))
                for name, limit in split.SIZES.items():
                    records[part+"/"+name] = copy_record(fd, name, limit, out/part/name)
    return records


def history(run):
    raw = bytearray()
    for i in range(split.N):
        state, pc, _ = split.read_segment(run/str(i))
        count = int.from_bytes(state[8:16], "little")
        check(len(state) >= 4992 and count and count*4 == len(pc), "invalid replay boundary")
        raw.extend(state[8:16])
        raw.extend(pc)
        raw.extend(state[16:4992])
    check(len(raw) == continuous.STEPS*4 + 4984*split.N, "wrong history size")
    return raw


def proof_inputs(run):
    sources, targets, report = heap_certificate.proof_inputs(run/"heap.bin", first=True)
    for name, theorems in THEOREMS.items():
        check(name not in sources, "module overlap")
        sources[name] = (HERE/(name+".lean")).read_bytes()
        targets[name] = name, theorems
    return sources, targets, report


def compile_runner(lean_bin, work, sources):
    """Compile the same sources audited by leanchecker in a fresh directory."""
    lean_bin, work = lean_bin.resolve(), work.resolve()
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(lean_bin)+os.pathsep+os.environ["PATH"])
    cs = []
    for name in NATIVE:
        path = work/(name+".lean")
        check(path.read_bytes() == sources[name], "changed "+name)
        cs.append(name+".c")
        subprocess.run([lean_bin/"lean", "-j1", "-s65536", "-c", cs[-1], path.name],
                       cwd=work, check=True, env=env, stdout=subprocess.DEVNULL)
    prog = work/"check-steps"
    subprocess.run([lean_bin/"leanc", "-O3", "-o", prog, *cs], cwd=work, env=env, check=True)
    for name in NATIVE:
        check((work/(name+".lean")).read_bytes() == sources[name], "changed "+name)
    return prog


def native(prog, run, temp, request, expected):
    check(digest(request) == BOOT, "unexpected boot request")
    packet = history(run)
    (temp/"schedule").write_bytes(packet)
    (temp/"boot").write_bytes(request)
    stream = run/"instructions.bin"
    output = temp/"result"
    call = subprocess.run([prog, temp/"boot", stream, temp/"schedule", output], check=True,
                          stdout=subprocess.PIPE, text=True)
    pc, reads, writes, walks, changes, size = map(int, call.stdout.split())
    check((pc, reads, writes, walks) == (0x340000000, 50923864, 418392, 217952040)
          and 0 < changes <= 97*continuous.STEPS and size == stream.stat().st_size,
          "wrong step totals")
    result = path_evidence.read_regular(output, 96, "missing execution output")
    check(len(result) == 96 and result.hex() == expected, "wrong publication")
    return dict(steps=continuous.STEPS, pc=pc, fetches=continuous.STEPS*4, reads=reads,
                writes=writes, table_bytes=walks, changed_slots=changes, result=expected,
                schedule_sha256=digest(packet), instruction_bytes=size)


def corruptions(prefix):
    """Return a small, damaged prefix and its exact expected failure site."""
    records = []
    start = 0
    while start+16 <= len(prefix):
        tags, data, direction, count = prefix[start+12:start+16]
        reg = start+16+tags+data*9
        end = reg+9*count
        if end > len(prefix):
            break
        records.append((start, start+16+tags, data, direction, reg, count, end))
        start = end
    cases = {}

    def change(label, index, offset, reason):
        end = records[index][-1]
        check(records[index][0] <= offset < end, "mutation outside record")
        buf = bytearray(prefix[:end])
        buf[offset] ^= 1
        cases[label] = (buf, index, reason)

    check(len(records) >= 100, "missing record prefix")
    for name, offset, reason in (("next", 0, "next PC"), ("word", 8, "fetched word"),
                                 ("root", 16, "byte events"), ("fetch", 24, "byte events"),
                                 ("register", 29, "register delta")):
        change(name, 0, offset, reason)
    for j, (p, first, size, writing, pos, count, end) in enumerate(records):
        if size:
            label = "write" if writing else "read"
            if label not in cases:
                change(label, j, first+8, "byte events")
                change(label+"_address", j, first, "byte events")
                change(label+"_direction", j, p+14, "byte events")
                change(label+"_walk", j, p+28, "byte events")
                change(label+"_order", j, first-1, "byte events")
        if count >= 2 and "duplicate" not in cases:
            buf = bytearray(prefix[:end])
            buf[pos+9] = buf[pos]
            cases["duplicate"] = buf, j, "register delta"
            buf = bytearray(prefix[:end-9])
            buf[p+15] -= 1
            cases["omitted"] = buf, j, "register delta"
            cases["short"] = prefix[:end-1], j, "bad record bounds"
        for k in range(pos, end, 9):
            slot = prefix[k]
            label = "flags" if slot == 32 else "high" if slot >= 34 and slot % 2 == 0 else None
            if label and label not in cases:
                change(label, j, k+8, "register delta")
    check(len(cases) == 20, "incomplete mutation coverage")
    return cases


def mutations(prog, run, temp):
    with (run/"instructions.bin").open("rb") as stream:
        cases = corruptions(stream.read(1 << 16))
    damaged = temp/"damaged"
    result = temp/"should-not-publish"
    rejected = {}
    for label, (data, index, reason) in cases.items():
        damaged.write_bytes(data)
        call = subprocess.run([prog, temp/"boot", damaged, temp/"schedule", result],
                              capture_output=True, text=True)
        check(call.returncode > 0 and f"step {index} PC " in call.stderr and
              ": "+reason in call.stderr and not result.exists(), "unexpected verdict: "+label)
        rejected[label] = {"step": index, "reason": reason}
    return rejected


def qualify(evidence, output, lean_bin, jobs, snapshot, sail_source, archive=None, runtime=None, gmp=None,
            correspondence=False):
    check((archive is not None and runtime is None and gmp is None) or
          (archive is None and runtime is not None and gmp is not None),
          "supply either --archive or both --runtime and --gmp")
    check(1 <= jobs <= 5, "choose one to five workers")
    request, _ = continuous.boot_image(*continuous.seg.fixtures(
        path_evidence.read_regular(evidence/"niuepay-vector/chain/measure", 128 << 20,
                                   "missing linked image"))[:2])
    check(digest(request) == BOOT, "unexpected boot request")
    output.mkdir(mode=0o700)
    model = None
    if archive is None:
        work = output/"model"
        work.mkdir()
        step_capture.prepare(work, snapshot, runtime)
        prog = step_capture.build(work, gmp)
        model = {p.name: digest(p.read_bytes()) for p in sorted(work.iterdir()) if p.is_file()}
        archive = output/"run"
        continuous.execute(prog, archive, request)
    with TemporaryDirectory(prefix="retail-steps-") as tmp:
        temp = Path(tmp)
        run = temp/"run"
        files = freeze(archive, run)
        counts = sail_heap.validate(run)
        sources, prints, heap = proof_inputs(run)
        retail = output/"retail"
        retail_seed_audit.qualify(evidence, retail, lean_bin, jobs, snapshot, sail_source, run)
        checked = json.loads((retail/"checked.json").read_bytes())
        base = json.loads((retail/"report.json").read_bytes())
        check(checked["request_sha256"] == BOOT, "different verified boot image")
        out = retail/"lean"
        version, modules = split.vector_verify.residual_verify.prove(sources, out, lean_bin,
                                                                     prints=prints)
        check(version == base["version"] and list(modules) == list(prints),
              "incomplete step qualification")
        prog = compile_runner(lean_bin, out, sources)
        execution = native(prog, run, temp, request, checked["result"])
        controls = mutations(prog, run, temp)
        if correspondence:
            extra = branch_proofs(retail, lean_bin, snapshot, sail_source, version, run, request)
    result = dict(version=version, model=model, boot=BOOT, files=files, modules=modules,
                  reports=sum(len(x["theorems"]) for x in modules.values()), controls=controls,
                  seed_reports=base["reports"], seed_modules=len(base["modules"]),
                  retail_sha256=digest((retail/"report.json").read_bytes()),
                  execution=execution, heap=heap, counts=counts,
                  mode="live Sail" if model else "archive replay without Sail execution")
    if correspondence:
        result["correspondence"] = extra
    write(output/"report.json", result)
    return result


def branch_proofs(retail, lean_bin, snapshot, sail_source, version, run, request):
    """Append to the private proof tree built by this run, never the archive."""
    if __package__:
        from . import sail_correspondence, sail_entry
    else:
        import sail_correspondence
        import sail_entry
    sites = json.loads((retail/"support.json").read_bytes())["sites"]
    sources, prints, report = sail_correspondence.proof_inputs(snapshot, sail_source, sites)
    sail_entry.extend(sources, prints, report, run, request)
    compiler, modules = split.vector_verify.residual_verify.prove(
        sources, retail/"lean", lean_bin, prints=prints)
    check(compiler == version and list(modules) == list(prints), "incomplete Sail qualification")
    return dict(**report, modules=modules, reports=sum(len(m["theorems"]) for m in modules.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("evidence", "output", "lean-bin", "snapshot", "sail-source"):
        parser.add_argument("--"+key, required=True, type=Path)
    parser.add_argument("--jobs", choices=range(1, 6), type=int, default=1)
    for key in ("archive", "runtime", "gmp"):
        parser.add_argument("--"+key, type=Path)
    parser.add_argument("--correspondence", action="store_true",
                        help="also check decoder arguments, projected branches and all 17 caller pieces in Lean")
    result = qualify(**vars(parser.parse_args()))
    if "correspondence" in result:
        detail = result["correspondence"]
        print(f"Checked {detail['ordinary']} projected decoder clauses and "
              f"{detail['branch_visits']} branch occurrences and {detail['entry']['steps']} "
              f"caller instructions in {detail['reports']} reports.")
    print(f"Checked {result['execution']['steps']} instructions, {result['reports']} additional "
          f"theorem reports and {len(result['controls'])} mutations.")


if __name__ == "__main__":
    main()
