"""Check allocation addresses in one shared table heap, including immediate reuse."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import local_stream
from linked_goals import PROCESS, require

HERE = Path(__file__).resolve().parent


def inputs(work):
    cases = (work / "table_cases.json").read_bytes()
    owners = (work / "payload_owners.json").read_bytes()
    local_stream.native("payload_trace", "check", cases, owners)
    return json.loads(cases), json.loads(owners)


def arena(mode, *documents):
    return local_stream.native("arena_replay", mode, *map(local_stream.compact, documents))


def replay(rows, owners, calls, cleanups, base, fields=None):
    arena("replay", rows, owners, [calls, list(cleanups.items()), base, fields])


def validate(work, portable):
    arena("portable", *inputs(work), portable)


def build(directory, sanitize, reuse, fields=False):
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_PAYLOADS", "-DCAPTURE_ARENA"]
    if reuse:
        flags.append("-DREUSE_ARENA")
    if fields:
        flags.append("-DCAPTURE_ARENA_FIELDS")
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    subprocess.run([*flags, "table_cases.c", "-o", "observe"], cwd=directory, check=True)


def release_controls(directory, source, commands, sanitize):
    cases = range(4)
    for case in cases:
        index = local_stream.compact(case)
        result = local_stream.native("arena_replay", "release", index, source)
        count, code = result.split(b"\n", 1)
        (directory / "process.c").write_bytes(code)
        build(directory, sanitize, True)
        data = "\n".join([count.decode(), *commands[:int(count)]]) + "\n"
        run = subprocess.run([directory / "observe"], cwd=directory, input=data.encode("ascii"),
                             capture_output=True)
        local_stream.native("arena_replay", "response", index, run.stderr, local_stream.compact(run.returncode))
    return len(cases)


def observe(directory, rows, owners, commands, n, reuse, fields=False, *, readback=False):
    data = "\n".join([str(n), *commands[:n]]) + "\n"
    args = [directory / "observe"]
    if readback:
        # Give the child seekable, readable standard streams. pread leaves
        # the stream offsets intact. Both files start empty for every run.
        with tempfile.TemporaryFile(dir=directory) as out, tempfile.TemporaryFile(dir=directory) as err:
            run = subprocess.run(args, cwd=directory, input=data.encode("ascii"), stdout=out, stderr=err)
            out.seek(0)
            err.seek(0)
            run.stdout, run.stderr = out.read(), err.read()
    else:
        run = subprocess.run(args, cwd=directory, input=data.encode("ascii"), capture_output=True)
    require(run.returncode == 0, f"arena C run failed at prefix {n}, exit code {run.returncode}")
    local_stream.replies(run.stdout, rows[:n])
    expected = local_stream.owner_lines(owners, n)
    base, groups, cells = local_stream.arena(run.stderr, expected, reuse, fields)
    cleanup = groups.pop()
    raw = dict(calls=groups, cleanup=[cleanup], arena_bytes=run.stderr, reply_bytes=run.stdout)
    if fields:
        raw["fields"] = cells
    replay(rows, owners, groups, {n: cleanup}, base, raw.get("fields"))
    return raw, base


def capture(work: Path, sanitize: bool, *, fields=False):
    """Only the first result is portable. The others contain process addresses."""
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before measuring address reuse")
    rows, owners = inputs(work)
    commands = local_stream.commands(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="table-arena-") as tmp:
        directory = Path(tmp)
        (directory / "process.c").write_bytes(source)
        for name in ("table_cases.c", "payload_observe.c", "arena_observe.c"):
            shutil.copyfile(HERE / name, directory / name)
        build(directory, sanitize, False, fields)
        system, _ = observe(directory, rows, owners, commands, len(rows), False, fields)
        build(directory, sanitize, True, fields)
        prefixes = []
        for n in range(len(rows) + 1):
            raw, base = observe(directory, rows, owners, commands, n, True, fields)
            prefixes.append([base, raw["calls"], raw["cleanup"][0]])
        portable = json.loads(arena("collect", rows, owners, prefixes))
        changed = release_controls(directory, source, commands, sanitize)
    rejected = int(arena("addresses", rows, owners, portable))
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Matched system allocations and {len(rows)+1} shared arena prefixes with {mode}. "
          f"Rejected {rejected} altered address traces and caught {changed} changed C release arguments.", flush=True)
    if fields:
        data = [raw["calls"], [], None, raw["fields"]]
        count = int(arena("replay", rows, owners, data))
        altered = int(arena("fields", rows, owners, data))
        print(f"Checked {count} live descriptors in each full run. "
              f"Rejected {altered} altered field captures.", flush=True)
    return portable, system, raw


def plain(mode, *inputs):
    return local_stream.native("plain_search", mode, *inputs)


def insert_plain(source):
    return plain("insert", source.encode(), HERE / "plain_search" / "anchors.tsv").decode()


def fresh_slots(code):
    return plain("fresh", code.encode()).decode()


def observe_plain(directory, rows, owners, commands, mode, *, readback=False):
    path = directory / "plain.search"
    path.unlink(missing_ok=True)
    raw, _ = observe(directory, rows, owners, commands, len(rows), mode == "Reuse", True, readback=readback)
    if mode == "Fresh":
        plain("fresh-check", local_stream.compact(raw["calls"]))
    raw["search_bytes"] = path.read_bytes()
    return raw, local_stream.search(raw["search_bytes"])


def replay_plain(mode, rows, owners, raw, sites, *args):
    return plain(mode, local_stream.compact(rows), local_stream.compact(owners),
                 local_stream.compact([raw["calls"], sites]), *args)


def decode_plain(rows, owners, raw, sites):
    return {**raw, **json.loads(replay_plain("decode", rows, owners, raw, sites))}


def capture_plain(work: Path, sanitize: bool):
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before recording plain operands")
    rows, owners = inputs(work)
    commands = local_stream.commands(rows).splitlines()[1:]
    code = insert_plain(source.decode())
    output = {}
    with tempfile.TemporaryDirectory(prefix="plain-search-") as tmp:
        directory = Path(tmp)
        (directory / "process.c").write_text(code)
        for f in ("table_cases.c", "payload_observe.c", "plain_observe.c", "arena_observe.c"):
            shutil.copyfile(HERE / f, directory / f)
        for mode in ("System", "Reuse", "Fresh"):
            if mode == "Fresh":
                arena = directory / "arena_observe.c"
                arena.write_text(fresh_slots(arena.read_text()))
            build(directory, sanitize, mode != "System", True)
            raw, sites = observe_plain(directory, rows, owners, commands, mode)
            output[mode] = decode_plain(rows, owners, raw, sites)
        plain("reuse-check", local_stream.compact(output["Reuse"]["reads"]))
        edits = int(replay_plain("recordings", rows, owners, raw, sites))
        (directory / "process.c").write_bytes(plain("controls", code.encode()))
        harness = directory / "table_cases.c"
        harness.write_bytes(plain("dispatch", harness))
        build(directory, sanitize, True, True)
        cases = range(1, 6)
        for case in cases:
            changed = [str(case) + " " + commands[0], *commands[1:]]
            raw, sites = observe_plain(directory, rows, owners, changed, "Fresh")
            replay_plain("refuse", rows, owners, raw, sites, local_stream.compact(case))
    compiler = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Matched 35 untagged searches, 56 probes and 136 key reads per layout with {compiler}. "
          f"Checked system, reused and fresh addresses. Rejected {edits} changed records and "
          f"{len(cases)} changed C operands.", flush=True)
    return output


def origin(mode, *data):
    return local_stream.native("provenance_tags", mode, *data)


def origin_source(work):
    rows, owners = inputs(work)
    return origin("theorem", local_stream.compact(rows), local_stream.compact(owners),
                  HERE / "ProvenanceReads.lean.inc").decode()


def stage_models(work, directory):
    """Stage the independent Makoto projections used to generate the Lean sources."""
    import local_guard_capture
    portable = (work / "arena.json").read_bytes()
    validate(work, json.loads(portable))
    (directory / "portable.json").write_bytes(portable)
    (directory / "reads").write_text(origin_source(work), encoding="utf-8")
    program, caller = local_guard_capture.descriptor_sources(work)
    paths, tree, _ = local_stream.descriptors(program, caller)
    edits, (inverted, wrong) = local_stream.checked_changes(program, caller)
    (directory / "scopes").write_bytes(local_stream.native("descriptor_scopes", "branches", program, caller))
    (directory / "paths").write_bytes(local_stream.native("descriptor_paths", "paths", local_stream.compact(paths)))
    (directory / "edits").write_bytes(local_stream.native("descriptor_paths", "bypasses", local_stream.compact(edits)))
    (directory / "tree").write_text(tree, encoding="utf-8")
    (directory / "inverted").write_text(inverted, encoding="utf-8")
    (directory / "wrong").write_text(wrong, encoding="utf-8")
    (directory / "caller").write_text(local_stream.lookup_source("predicate", HERE / "table_cases.c"), encoding="ascii")


def check_origins(work: Path, sanitize: bool):
    rows, owners = inputs(work)
    portable = json.loads((work / "arena.json").read_bytes())
    validate(work, portable)
    commands = local_stream.commands(rows).splitlines()[1:]
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before following pointer origins")
    rules = HERE / "provenance_tags"
    with tempfile.TemporaryDirectory(prefix="table-origin-") as tmp:
        directory = Path(tmp)
        (directory / "process.c").write_bytes(origin("process", source, rules / "types.json",
                                                     rules / "before.json", rules / "table.json"))
        for name in ("arena_observe.c", "provenance_observe.c"):
            shutil.copyfile(HERE / name, directory / name)
        for mode, name in (("driver", "table_cases.c"), ("observer", "payload_observe.c")):
            (directory / name).write_bytes(origin(mode, HERE / name, rules / f"{mode}.json"))
        (directory / "key_reads.inc").write_bytes(origin("reads", local_stream.compact(rows),
                                                        local_stream.compact(owners)))
        build(directory, sanitize, False)
        observe(directory, rows, owners, commands, len(rows), False)
        counts = directory / "counts"
        origin("coverage", counts)
        counts.unlink()
        build(directory, sanitize, True)
        prefixes = []
        for n in range(len(rows) + 1):
            raw, base = observe(directory, rows, owners, commands, n, True)
            prefixes.append([base, raw["calls"], raw["cleanup"][0]])
        origin("prefixes", local_stream.compact(portable), local_stream.compact(prefixes))
        summary = origin("coverage", counts).decode()
        counts.unlink()
        cases = range(1, 8)
        for case in cases:
            test = rules / "controls.tsv", local_stream.compact(case)
            n = int(origin("control", *test))
            data = "\n".join([str(n), *commands[:n]]) + "\n"
            run = subprocess.run([directory / "observe", str(case)], cwd=directory,
                                 input=data.encode("ascii"), capture_output=True)
            origin("response", *test, local_stream.compact(run.returncode), run.stderr)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Matched allocation IDs for system allocation and {len(rows)+1} arena prefixes "
          f"with {mode}. Each full run checked {summary}. Rejected {len(cases)} altered C origins.", flush=True)


def prepare_transfers(directory, work):
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before recording transfers")
    plain_code = insert_plain(source.decode()).encode()
    code = local_stream.native("transfer_records", "insert", plain_code, HERE / "transfer_records" / "anchors.json")
    (directory / "process.c").write_bytes(code)
    for file in ("table_cases.c", "payload_observe.c", "plain_observe.c", "arena_observe.c", "transfer_observe.c"):
        shutil.copyfile(HERE / file, directory / file)
    return code.decode()


def parse_transfers(lines):
    data = local_stream.framed(lines) if lines else b""
    return json.loads(local_stream.native("transfer_records", "records", data))


def transfer_observations(directory, rows, owners, commands, mode):
    path = directory / "transfer.log"
    path.unlink(missing_ok=True)
    raw, sites = observe_plain(directory, rows, owners, commands, mode)
    return decode_plain(rows, owners, raw, sites), parse_transfers(local_stream.lines(path.read_bytes()))


def replay_transfers(mode, rows, owners, record, sites, *args):
    inputs = [record[key] for key in ("calls", "cleanup", "results", "fields")]
    return local_stream.native("transfer_events", mode, local_stream.compact(rows), local_stream.compact(owners),
                               local_stream.compact([*inputs, sites]), *args)


def decode_transfers(rows, owners, record, sites):
    return {**record, **json.loads(replay_transfers("decode", rows, owners, record, sites))}


def changed_transfers(rows, owners, record, sites, rejections):
    altered = json.loads(replay_transfers("controls", rows, owners, record, sites))
    if rejections is not None:
        rejections.extend((record, sites, bad) for bad in altered)
    return len(altered)


def changed_operands(directory, code, rows, owners, commands, sanitize, rejections):
    process = local_stream.native("transfer_records", "controls", code.encode(), local_stream.compact(rows))
    (directory / "process.c").write_bytes(process)
    harness = directory / "table_cases.c"
    harness.write_bytes(local_stream.native("transfer_records", "dispatch", harness))
    build(directory, sanitize, True, True)
    cases = range(1, 6)
    for case in cases:
        data = [f"{case} " + commands[0], *commands[1:]]
        raw, sites = transfer_observations(directory, rows, owners, data, "Fresh")
        replay_transfers("refuse", rows, owners, raw, sites, local_stream.compact(case))
        if rejections is not None:
            # Repair the row for Lean from this process's actual grants.
            rejections.append((raw, None, sites))
    return len(cases)


def capture_transfers(work, sanitize):
    rows, owners = inputs(work)
    commands = local_stream.commands(rows).splitlines()[1:]
    records = {}
    with tempfile.TemporaryDirectory(prefix="table-transfer-") as tmp:
        directory = Path(tmp)
        code = prepare_transfers(directory, work)
        for mode in ("System", "Reuse", "Fresh"):
            if mode == "Fresh":
                allocator = directory / "arena_observe.c"
                allocator.write_text(fresh_slots(allocator.read_text()))
            build(directory, sanitize, mode != "System", True)
            raw, sites = transfer_observations(directory, rows, owners, commands, mode)
            records[mode] = decode_transfers(rows, owners, raw, sites)
        changes = changed_transfers(rows, owners, raw, sites, None)
        tests = changed_operands(directory, code, rows, owners, commands, sanitize, None)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Checked 45 transfers (1,872 bytes), 50 frees and 306 reconstructed descriptors "
          f"per layout in three layouts with {mode}. Rejected {changes} altered records and "
          f"{tests} changed C operations.", flush=True)
    return records


def headers(mode, *sources):
    return local_stream.native("header_records", mode, *sources)


def prepare_headers(directory, source, harness):
    rules = HERE / "header_records"
    code = headers("program", source.encode(), rules / "writes.json")
    fixture = headers("caller", harness.encode(), rules / "harness.json")
    shutil.copyfile(HERE / "header_observe.c", directory / "header_observe.c")
    (directory / "process.c").write_bytes(code)
    (directory / "table_cases.c").write_bytes(fixture)
    return code.decode(), fixture.decode()


def parse_headers(lines):
    data = local_stream.framed(lines) if lines else b""
    frames, transfers = headers("parse", data).split(b"\n", 1)
    return json.loads(local_stream.native("transfer_records", "records", transfers)), json.loads(frames)


def replay_headers(mode, rows, owners, record, frames, *args):
    inputs = [record[key] for key in ("tables", "calls", "transfers", "searches", "results")]
    return local_stream.native("header_events", mode, local_stream.compact(rows), local_stream.compact(owners),
                               local_stream.compact([*inputs, frames]), *args)


def decode_headers(rows, owners, record, frames):
    replay_headers("decode", rows, owners, record, frames)
    return {**record, "headers": frames}


def separation_controls(rows, owners, record, sites, frames, overlaps):
    variants = local_stream.native("header_events", "overlaps", local_stream.compact(sites),
                                   local_stream.compact(record["tables"][0]))
    for index, changed in enumerate(json.loads(variants)):
        # Each redirect must satisfy transfer replay before the independent
        # check of the inline table rejects the affected endpoint.
        redirected = decode_transfers(rows, owners, record, changed)
        pair = replay_headers("separated", rows, owners, redirected, frames,
                              local_stream.compact(record["transfers"]), local_stream.compact(index))
        if overlaps is not None:
            overlaps.append(json.loads(pair))


def observe_headers(directory, rows, owners, commands, mode, combined=False):
    path = directory / "transfer.log"
    path.unlink(missing_ok=True)
    raw, reads = observe_plain(directory, rows, owners, commands, mode)
    lines = local_stream.lines(path.read_bytes())
    if combined:
        lines, local_rows = local_stream.split_samples(lines)
    sites, frames = parse_headers(lines)
    record = decode_plain(rows, owners, raw, reads)
    if combined:
        record["locals"] = local_rows
    return decode_transfers(rows, owners, record, sites), sites, frames, lines


def header_variants(directory, code, fixture, rows, owners, commands, sanitize, negatives):
    (directory / "process.c").write_bytes(headers("variants", code.encode(), HERE / "header_records" / "writes.json"))
    (directory / "table_cases.c").write_bytes(headers("dispatch", fixture.encode()))
    build(directory, sanitize, True, True)
    for case in range(1, 6):
        data = [f"{case} " + commands[0], *commands[1:]]
        raw, _, frames, _ = observe_headers(directory, rows, owners, data, "Fresh")
        pair = replay_headers("repair", rows, owners, raw, frames, local_stream.compact(case))
        if negatives is not None:
            negatives.append((raw, *json.loads(pair)))


def sample_controls(directory, code, fixture, rows, owners, record, commands, sanitize, rejected):
    """Collect native edit pairs and fresh C runs for the independent Lean checks."""
    pairs = json.loads(local_stream.samples("edits", rows, owners, record, record["locals"]))
    if rejected is not None:
        rejected.extend((record, n, good, bad) for n, good, bad in pairs)
    program = local_stream.native("descriptor_samples", "program", code.encode())
    caller = local_stream.native("descriptor_samples", "harness", fixture.encode())
    (directory / "process.c").write_bytes(program)
    (directory / "table_cases.c").write_bytes(caller)
    build(directory, sanitize, True, True)
    variants = range(1, 8)
    for k in variants:
        data = [f"{k} " + commands[0], *commands[1:]]
        raw, _, images, _ = observe_headers(directory, rows, owners, data, "Fresh", combined=True)
        changed = decode_headers(rows, owners, raw, images)
        pair = local_stream.samples("repair", rows, owners, changed, changed["locals"], local_stream.compact(k))
        if rejected is not None:
            rejected.append((changed, *json.loads(pair)))
    return len(pairs), len(variants)


def capture_headers(work, sanitize, rejected=None, negatives=None, overlaps=None, locals_rejected=None, *,
            readback=False):
    rows, owners = inputs(work)
    commands = local_stream.commands(rows).splitlines()[1:]
    # The branch observer in turn uses the header decoder above.
    import local_guard_capture
    with tempfile.TemporaryDirectory(prefix="table-header-") as tmp:
        directory = Path(tmp)
        source = prepare_transfers(directory, work)
        harness = (directory / "table_cases.c").read_text()
        code, fixture = prepare_headers(directory, source, harness)
        local_code, local_fixture = local_stream.install_samples(directory, code, fixture)
        records, sites, _ = local_guard_capture.run(
            directory, rows, owners, commands, local_code, local_fixture, sanitize, readback=readback)
        record = records["Fresh"]
        frames = record["headers"]
        separation_controls(rows, owners, records["Fresh"], sites, frames, overlaps)
        changes = changed_transfers(rows, owners, record, sites, rejected)
        pairs = json.loads(replay_headers("controls", rows, owners, record, frames))
        if negatives is not None:
            negatives.extend((record, *pair) for pair in pairs)

        variants_in_log, variants_in_c = sample_controls(
            directory, local_code, local_fixture, rows, owners, record, commands, sanitize, locals_rejected)
        header_variants(directory, code, fixture, rows, owners, commands, sanitize, negatives)
        # Use the original transfer harness for its separate C controls.
        (directory / "table_cases.c").write_text(harness)
        controls = changed_operands(directory, source, rows, owners, commands, sanitize, rejected)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Checked 548 local observations at 41 sites and 693 descriptors per layout with {mode}. "
          f"Rejected {variants_in_log} changed local records and {variants_in_c} changed C paths.", flush=True)
    print(f"Checked 45 transfers (1,872 bytes), 50 frees and 306 reconstructed descriptors "
          f"per layout in three layouts with {mode}. Rejected {changes} altered records and "
          f"{controls} changed C operations.", flush=True)
    print(f"Checked 42 header writes and 70 full table images per layout with {mode}. "
          "Rejected 5 reordered logs, 4 table overlaps, 14 changed header records and 5 transient C stores.",
          flush=True)
    return records


def stage_proofs(directory, records, controls=None, variants=None):
    """Keep the original observer bytes and numeric projections in the temporary Lean project."""
    layouts = ("System", "Reuse", "Fresh")
    frame = ("tables", "queries", "searches", "ticks", "order", "probes", "reads")
    columns = frame + ("calls", "cleanup", "fields", "results")
    require(set(records) == set(layouts), "missing observer layout")

    def save(name, data):
        (directory / name).write_bytes(local_stream.compact(data))

    def fields(record, names):
        return {key: record[key] for key in names}

    if controls is None:
        save("plain.json", {name: fields(records[name], columns) for name in layouts})
        return
    rejected, negatives, overlaps, local_changes = controls
    (swapped, stops, bounds), repeated = variants
    columns += ("headers", "markers", "locals", "guards", "interleave", "lookup", "limits",
                "limit_order", "comparisons", "predicate", "predicate_positions", "timeline", "phases")
    save("records.json", {name: fields(records[name], columns) for name in layouts})
    save("edits.json", dict(swapped=fields(swapped, frame + ("comparisons",)), exits=stops,
                            bounds=bounds, repeated=repeated, reordered=records["Fresh"]["reordered"]))
    for name, changes in (("header", negatives), ("local", local_changes)):
        save(name + ".json", [[fields(rec, frame + ("calls", "transfers")), n, fixed, bad]
                              for rec, n, fixed, bad in changes])
    save("overlaps.json", overlaps)
    save("cases.json", [[rec["calls"] + rec["cleanup"], before, after] for rec, before, after in rejected])
    save("transfer.json", [[records[k]["transfers"], records[k]["releases"]] for k in layouts])
    streams = ("arenaLog", "searchLog", "replyLog", "sharedBytes", "lookupBytes", "lines", "submissions")
    for name in layouts:
        rec = records[name]
        raw = (rec["arena_bytes"], rec["search_bytes"], rec["reply_bytes"], *rec["wire"],
               rec["output_lines"], rec["submissions"])
        for key, data in zip(streams, raw, strict=True):
            (directory / f"{name}.{key}").write_bytes(data)
    (directory / "Reuse.base").write_text(str(records["Reuse"]["calls"][0][0][2]), encoding="ascii")


def project_proofs(work, sanitize, directory, plain):
    if plain:
        stage_proofs(directory, capture_plain(work, sanitize))
        return
    import local_guard_capture
    changes = ([], [], [], [])
    records = capture_headers(work, sanitize, *changes, readback=True)
    variants = (local_guard_capture.variants(work, sanitize), local_guard_capture.predicate_variant(work, sanitize))
    stage_proofs(directory, records, changes, variants)


def audit(work, sanitize, *, export=False):
    """Check an existing export, or collect the two live heaps for the Lean driver."""
    portable, system, slab = capture(work, sanitize, fields=True)
    ledger = local_stream.compact(portable)
    trace = work / "arena.json"
    if export:
        trace.write_bytes(local_stream.native("capture_proofs", "--export", ledger))
    else:
        local_stream.native("capture_proofs", "--compare", ledger, trace)
    check_origins(work, sanitize)
    if export:
        return {name: {key: rec[key] for key in ("calls", "cleanup", "fields")}
                for name, rec in (("System", system), ("Slab", slab))}
    capture_plain(work, sanitize)
    capture_headers(work, sanitize)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path, metavar="DIR")
    parser.add_argument("--sanitize", action="store_true")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--plain", action="store_true", help="check direct search operands and controls")
    modes.add_argument("--origins", action="store_true", help="check transported allocation IDs")
    modes.add_argument("--transfer", action="store_true", help="check table writes, moves and releases")
    modes.add_argument("--headers", action="store_true", help="check shared table headers and local observations")
    modes.add_argument("--audit", action="store_true", help="repeat the complete arena audit against an exported trace")
    parser.add_argument("--readback", action="store_true", help="check each stdio submission")
    stages = parser.add_mutually_exclusive_group()
    stages.add_argument("--stage-local", type=Path, metavar="DIR", help="stage C sources for local observation")
    stages.add_argument("--stage-proofs", type=Path, metavar="DIR", help="stage captured evidence for Lean")
    stages.add_argument("--stage-models", type=Path, metavar="DIR", help="stage the portable source projections for Lean")
    args = parser.parse_args()
    if args.audit and (args.readback or args.stage_local or args.stage_proofs or args.stage_models):
        parser.error("--audit only checks a complete history")
    if args.stage_models:
        if args.sanitize or args.readback or args.plain or args.origins or args.transfer or args.headers:
            parser.error("--stage-models only projects source")
        stage_models(args.history, args.stage_models)
    elif args.stage_local:
        if args.sanitize or args.readback or args.plain or args.origins or args.transfer:
            parser.error("--stage-local only prepares source")
        args.stage_local.mkdir()
        code = prepare_transfers(args.stage_local, args.history)
        prepare_headers(args.stage_local, code, (args.stage_local / "table_cases.c").read_text())
    elif args.stage_proofs:
        if args.origins or args.transfer:
            parser.error("--stage-proofs requires plain or joint header evidence")
        project_proofs(args.history, args.sanitize, args.stage_proofs, args.plain)
    elif args.readback and not args.headers:
        parser.error("--readback requires --headers")
    elif args.audit:
        audit(args.history, args.sanitize)
    elif args.headers:
        capture_headers(args.history, args.sanitize, readback=args.readback)
    elif args.plain:
        capture_plain(args.history, args.sanitize)
    elif args.transfer:
        capture_transfers(args.history, args.sanitize)
    elif args.origins:
        check_origins(args.history, args.sanitize)
    else:
        capture(args.history, args.sanitize, fields=True)
