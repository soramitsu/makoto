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
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import path_evidence, retail_seed_audit, vector_continuous as continuous
else:
    import path_evidence
    import retail_seed_audit
    import vector_continuous as continuous

split = continuous.split
check, digest, write = continuous.check, continuous.digest, continuous.write
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

CHECKER = "reconciliation/step_controls"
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
    def records():
        for i in range(split.N):
            state, pc, _ = split.read_segment(run/str(i))
            yield state
            yield pc
    return run_checker(CHECKER, ["history"], records())


def snapshot_inputs(path, samples=20_069_980, mode="plain"):
    """Read the module plan and generated files from the native snapshot reader."""
    with TemporaryDirectory(prefix="heap-sources-") as tmp:
        work = Path(tmp)
        extra = []
        if mode == "epoch":
            epoch = run_checker("reconciliation/heap_monitor", ["epoch", path.parent], [])
            extra.append(epoch)
        args = ["prepare", path, str(samples), work, path.parent, mode]
        plan = run_checker("reconciliation/heap_witnesses", args, extra)
        names, _, targets, report = json.loads(plan)
        sources = {name: ((work if (work/(name+".lean")).exists() else HERE)/(name+".lean")).read_bytes()
                   for name in names}
        return sources, {k: tuple(targets[k]) for k in names}, report


def proof_inputs(run):
    sources, targets, report = snapshot_inputs(run/"heap.bin", mode="first")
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
    result = path_evidence.read_regular(output, 96, "missing execution output")
    return json.loads(run_checker(CHECKER, ["publication"], [
        call.stdout.encode(), str(stream.stat().st_size).encode(), result, expected.encode(), packet]))


def corruptions(prefix):
    """Decode the Makoto proposals in instruction order."""
    proposals = run_checker(CHECKER, ["damaged"], [prefix])
    cases = {}
    for line in proposals.decode("ascii").splitlines():
        label, index, reason, payload = line.split("\t")
        cases[label] = bytes.fromhex(payload), int(index), reason
    return cases


def mutations(prog, run, temp):
    with (run/"instructions.bin").open("rb") as stream:
        prefix = stream.read(1 << 16)
    damaged = temp/"damaged"
    result = temp/"should-not-publish"
    observations = []
    cases = corruptions(prefix)
    for data, _, _ in cases.values():
        damaged.write_bytes(data)
        call = subprocess.run([prog, temp/"boot", damaged, temp/"schedule", result],
                              capture_output=True, text=True)
        observations.append([call.returncode, call.stderr, result.exists()])
        # Stop before invoking the runner again if any check failed.
        if len(observations) < len(cases):
            run_checker(CHECKER, ["pending"], [prefix, encoded(observations)])
    return json.loads(run_checker(CHECKER, ["verdicts"], [prefix, encoded(observations)]))


def instrument(work):
    names = ("vector_continuous.h", "vector_sail.c", "vector_trace.h", "rts.c")
    inputs = [(work / name).read_bytes() for name in names]
    header, runtime = run_checker(CHECKER, ["instrument"], inputs).split(b"\0")
    (work / "step_stream.h").write_bytes((HERE / "step_stream.h").read_bytes())
    (work / "vector_continuous.h").write_bytes(header)
    (work / "rts.c").write_bytes(runtime)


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
        continuous.prepare(work, snapshot, runtime)
        instrument(work)
        subprocess.run(["sh", HERE/"heap_sources/build.sh", work, gmp], check=True)
        prog = work.resolve()/"sail-steps"
        model = {p.name: digest(p.read_bytes()) for p in sorted(work.iterdir()) if p.is_file()}
        archive = output/"run"
        continuous.execute(prog, archive, request)
    with TemporaryDirectory(prefix="retail-steps-") as tmp:
        temp = Path(tmp)
        run = temp/"run"
        files = freeze(archive, run)
        counts = json.loads(run_checker("reconciliation/heap_monitor", ["decode"], [
            path_evidence.read_regular(run/"heap.bin", 4_718_640, "invalid heap snapshots"),
            path_evidence.read_regular(run/"heap-counts.bin", 96, "invalid heap counters"),
            (20_069_980).to_bytes(8, "little")]))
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


ENTRY = "reconciliation/entry_pieces"
ENTRY_SIZE = 8260


def entry_buffers(raw):
    return [(size, int(value, 16)) for size, value in json.loads(run_checker(ENTRY, ["buffers"], [raw]))]


def entry_slices(run):
    """The reader walks the original recording, retaining only the even pieces."""
    sizes = [(run/str(i)/"pc.bin").stat().st_size for i in range(33)]
    data = run_checker(ENTRY, ["slices"], [encoded(sizes)], trailing=[run/"instructions.bin"])
    positions, raw = data.split(b"\n", 1)
    offset = 0
    for i, index, size in json.loads(positions):
        yield i, index, raw[offset:offset+size]
        offset += size
    check(offset == len(raw), "incorrect stream coverage")


def entry_sources(sources, prints, report, run, boot):
    def checkpoint(i):
        with (run/str(i)/"out").open("rb") as stream:
            return stream.read(4992)[16:]

    check(len(boot) == 50542768, "wrong boot image")
    sources["SailEntry"] = (HERE/"SailEntry.lean").read_bytes()
    prints["SailEntry"] = ("SailEntry", "written erase independent")
    observations = []
    for i, index, raw in entry_slices(run):
        inputs = [boot[:5416], checkpoint(i), (run/str(i)/"pc.bin").read_bytes(), raw]
        if i:
            inputs.append(checkpoint(i-1))
        result = run_checker(ENTRY, ["piece", str(i), str(index)], inputs)
        info, module = result.split(b"\n", 1)
        name = f"SailPiece{i:02d}"
        sources[name] = module
        prints[name] = (name, "schedule observed unobserved controls")
        observations.append(json.loads(info))
    report["entry"] = json.loads(run_checker(ENTRY, ["summary"], [encoded(observations)]))


def branch_proofs(retail, lean_bin, snapshot, sail_source, version, run, request):
    """Append to the private proof tree built by this run, never the archive."""
    if __package__:
        from . import sail_correspondence
    else:
        import sail_correspondence
    sites = json.loads((retail/"support.json").read_bytes())["sites"]
    sources, prints, report = sail_correspondence.proof_inputs(snapshot, sail_source, sites)
    entry_sources(sources, prints, report, run, request)
    compiler, modules = split.vector_verify.residual_verify.prove(
        sources, retail/"lean", lean_bin, prints=prints)
    check(compiler == version and list(modules) == list(prints), "incomplete Sail qualification")
    return dict(**report, modules=modules, reports=sum(len(m["theorems"]) for m in modules.values()))


def controls():
    """Collect observations on real descriptors and the instruction and caller readers."""
    from unittest.mock import patch

    kinds, hooks, modes, edits = json.loads(run_checker(CHECKER, ["stimuli"], []))
    replies = []

    def record(operation, *args, error=ValueError, **kwargs):
        try:
            operation(*args, **kwargs)
        except error as caught:
            replies.append(str(caught) if error is ValueError else error.__name__)
        else:
            replies.append(None)

    with TemporaryDirectory(prefix="step-archive-controls-") as tmp:
        work = Path(tmp)
        run = work/"archive"
        run.mkdir()
        for name in LIMITS:
            (run/name).write_bytes(b"a")
        for j in range(33):
            part = run/str(j)
            part.mkdir()
            for name in split.SIZES:
                (part/name).write_bytes(bytes([j]))

        out = work/"copy"
        files = freeze(run, out)
        target = run/"instructions.bin"
        target.write_bytes(b"replacement")
        summary = [len(files), (out/target.name).read_text(), files["32/out"]["sha256"]]
        record(freeze, run, out, error=FileExistsError)
        extra = run/"8/extra"
        extra.touch()
        record(freeze, run, work/"unknown")
        extra.unlink()
        (run/"heap-counts.bin").unlink()
        record(freeze, run, work/"missing")
        (run/"heap-counts.bin").write_bytes(b"a")

        link = work/"root"
        link.symlink_to(run)
        record(freeze, link, work/"bad-root", error=OSError)
        part = run/"2"
        part.rename(work/"moved")
        part.symlink_to(work/"moved")
        record(freeze, run, work/"bad-part", error=OSError)
        part.unlink()
        (work/"moved").rename(part)
        target.unlink()
        for kind in kinds:
            if kind == "fifo":
                os.mkfifo(target)
            elif kind == "link":
                target.symlink_to(run/"control.bin")
            else:
                with target.open("xb") as stream:
                    if kind == "large":
                        stream.truncate(LIMITS[target.name]+1)
            record(freeze, run, work/kind)
            target.unlink()
        target.write_bytes(b"a")

        path = run/"control.bin"
        new = work/"new"
        new.write_bytes(b"b")
        real_open = os.open

        def swap(*args, **kwargs):
            os.replace(new, path)
            return real_open(*args, **kwargs)

        with directory(run) as fd, patch.object(os, "open", swap):
            record(copy_record, fd, path.name, LIMITS[path.name], work/"out")

        observer = work/"observer"
        observer.mkdir()
        for name in continuous.ADAPTER:
            (observer/name).write_bytes((HERE/name).read_bytes())
        with (observer/"vector_continuous.h").open("ab") as stream:
            stream.write(b" ")
        (observer/"rts.c").write_bytes(b"")
        record(instrument, observer)
        for hook in hooks:
            record(run_checker, CHECKER, ["hook"], [hook.encode()])
        for mode in modes:
            params = {key: run if key == "archive" else work for key in mode}
            record(qualify, None, None, None, 1, None, None, **params)
        record(history, run)
        record(corruptions, bytes(25))

        first = run/"0/pc.bin"
        record(list, entry_slices(run))
        first.write_bytes(bytes(4))
        record(list, entry_slices(run))
        target.write_bytes(bytes([255])*16)
        record(list, entry_slices(run))
        first.write_bytes(bytes(4*97))
        target.write_bytes(bytes(16*97))
        record(list, entry_slices(run))
        print(run_checker(CHECKER, ["archive"], [encoded(summary+[replies])]).decode(), end="")

    if os.environ.get("MAKOTO_TEST_STEP_RUN"):
        run = Path(os.environ["MAKOTO_TEST_STEP_RUN"])
        with (run/"instructions.bin").open("rb") as stream:
            original = stream.read(ENTRY_SIZE)
        records = entry_buffers(original)
        restored = b"".join(v.to_bytes(n, "little") for n, v in records)
        replies.clear()
        record(entry_buffers, original[:-1])
        record(entry_buffers, original+b"\0")
        for offset, value in edits:
            damaged = bytearray(original)
            damaged[offset] = value
            record(entry_buffers, damaged)
        segments = list(entry_slices(run))
        last = segments[-1][2]
        with (run/"instructions.bin").open("rb") as stream:
            stream.seek(-len(last), os.SEEK_END)
            tail = stream.read()
        summary = [len(records), replies, [[i, at] for i, at, _ in segments],
                   sum(len(data) for _, _, data in segments)]
        inputs = [encoded(summary), original, restored, tail, last]
        print(run_checker(CHECKER, ["callers"], inputs).decode(), end="")

        # Only this test mode accepts a path to a trusted local runner.
        # Never choose an executable from an archive.
        if os.environ.get("MAKOTO_TEST_STEP_RUNNER"):
            runner = Path(os.environ["MAKOTO_TEST_STEP_RUNNER"])
            root = HERE.parents[2]/"target/services-02"
            boot, _ = continuous.boot_image(*continuous.seg.fixtures(
                (root/"niuepay-vector/chain/measure").read_bytes())[:2])
            check(digest(boot) == BOOT, "unexpected boot request")
            with TemporaryDirectory(prefix="step-runner-controls-") as tmp:
                temp = Path(tmp)
                (temp/"boot").write_bytes(boot)
                (temp/"schedule").write_bytes(history(run))
                rejected = mutations(runner, run, temp)
            print(f"Runner rejected {len(rejected)} damaged prefixes.")


def main():
    if sys.argv[1:] == ["--controls"]:
        controls()
        return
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
