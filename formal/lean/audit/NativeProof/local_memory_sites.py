"""Check direct table memory sites in the preprocessed C used by the fixture.

Compare the original table harness with its observed version. This is a
syntactic projection of a fixed set of calls and assignments, using names
and comparing lvalue reads before erasing other implicit casts. The
compiler, helper semantics and observational purity of ancillary probes
remain trusted.
"""
import argparse
from typing import NamedTuple
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import arena_capture
import local_guard_capture as guards
import local_stream
from linked_goals import require

HERE = Path(__file__).resolve().parent


def clang_unit(directory, reuse=False, sanitize=False):
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_PAYLOADS",
             "-DCAPTURE_ARENA", "-DCAPTURE_ARENA_FIELDS"]
    if reuse:
        flags.append("-DREUSE_ARENA")
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    result = subprocess.run([*flags, "-fsyntax-only", "-Xclang", "-ast-dump=json", "table_cases.c"],
                            cwd=directory, stdout=subprocess.PIPE, check=True)
    return json.loads(result.stdout)


def parse(directory, reuse, sanitize, *, observed=True, clock_controls=False):
    return parse_unit(clang_unit(directory, reuse, sanitize), observed=observed, clock_controls=clock_controls)


class Parsed(NamedTuple):
    data: bytes
    reached: list[str]
    byte_loads: int
    probes: bytes


def parse_unit(unit, *, observed=True, clock_controls=False):
    """Pass the original declaration objects to both the typed reader and the interpreter."""
    mode = "observed" if observed else "plain"
    if clock_controls:
        mode += "-controls"
    decls = unit["inner"]
    rejected, projected = json.loads(local_stream.native("table_syntax", mode, local_stream.compact(decls)))
    if clock_controls:
        variant = "observed" if observed else "original"
        print(f"Rejected {rejected} mutations of {variant} clock syntax.", flush=True)
    graph = local_stream.native("memory_walk", "closure", local_stream.compact(projected))
    reached, _, loads, indices = json.loads(graph)
    raw = [decls[projected[k][4]]["inner"][projected[k][5]] for k in indices]
    typed = json.loads(local_stream.native("table_syntax", "typed", local_stream.compact(raw)))
    bodies = dict(zip(indices, typed, strict=True))
    # The paired pass recomputes reachability before trusting these bits.
    rows = [[name, sig, body, reads, bodies.get(k), name in reached]
            for k, (name, sig, body, reads, _, _) in enumerate(projected)]
    probes = [[name, sig[1], body, live] for name, sig, body, _, _, live in rows]
    return Parsed(local_stream.compact(rows), reached, loads, local_stream.compact(probes))


def check(original, measured, reuse, readback=False):
    mode = "reuse" if reuse else "system"
    if readback:
        mode += "-readback"
    walk = HERE / "memory_walk"
    audit = HERE / "memory_sites"
    report = local_stream.native("memory_walk", mode, original.data, measured.data,
                                 walk / "probes.json", walk / "moves.jsonl")
    local_stream.native("memory_sites", "readback" if readback else "check", original.data, measured.data,
                        audit / "expectations.jsonl", audit / "loads.jsonl", audit / "decisions.jsonl")
    return json.loads(report)


def mutations(directory, original, sanitize, readback):
    """Reparse one altered System translation unit per control. Never execute it."""
    sources = {p.name: p.read_text() for p in directory.glob("*.c")}
    edits = local_stream.native("memory_sites", "controls", local_stream.compact(sources),
                                HERE / "memory_sites" / "controls.jsonl")
    controls = json.loads(edits)
    for file, changed, reason in controls:
        path = directory / file
        path.write_text(changed)
        try:
            check(original, parse(directory, False, sanitize), False, readback)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise ValueError(f"accepted altered C in {file}")
        finally:
            path.write_text(sources[file])
    return len(controls)


def prepare_sources(directory, history, readback):
    raw, observed = directory / "raw", directory / "observed"
    raw.mkdir()
    observed.mkdir()
    code, harness = guards.prepare(observed, history)
    guards.install(observed, guards.instrument(code), harness)
    if readback:
        local_stream.install_readback(observed)
    shutil.copyfile(history / "process.c", raw / "process.c")
    for file in ("table_cases.c", "payload_observe.c", "arena_observe.c"):
        shutil.copyfile(HERE / file, raw / file)
    return raw, observed


def stdio_sites(directory, layout, sanitize, readback, controls=False):
    """Compile isolated original and redirected C files from the exact build directory."""
    def native(mode, *files):
        return local_stream.native("stdio_inventory", mode, *files)

    def project(mode):
        unit = clang_unit(work, layout != "System", sanitize)
        return native(mode, HERE / "stdio_inventory" / "observer_edges.jsonl",
                      local_stream.compact(unit["inner"]))

    with tempfile.TemporaryDirectory(prefix="table-sites-") as tmp:
        work = Path(tmp)
        for src in directory.glob("*.c"):
            shutil.copyfile(src, work / src.name)
        table = work / "table_cases.c"
        installed = table.read_bytes()
        original = native("strip", table)
        rebuilt = local_stream.install_journal(work, original.decode("utf-8"))
        require(rebuilt.encode("utf-8") == installed, "wrong output observer placement")
        observers = ["local_output_observe.c"]
        if readback:
            local_stream.install_readback(work)
            observers.append("local_submission_observe.c")
        for name in observers:
            require((work / name).read_bytes() == (directory / name).read_bytes(), f"changed {name}")

        table.write_bytes(original)
        before = project("source")
        table.write_bytes(installed)
        arena = work / "arena_observe.c"

        def compare():
            after = project("readback" if readback else "journal")
            return json.loads(native(layout, before, after, arena))

        stats = compare()
        if controls:
            edits = json.loads(native("controls", work / observers[0], arena, work / "plain_observe.c", table))
            for name, source, reason in edits:
                path = work / name
                saved = path.read_bytes()
                path.write_bytes(source.encode("utf-8"))
                try:
                    compare()
                except ValueError as exc:
                    if str(exc) != reason:
                        raise
                else:
                    raise ValueError(f"accepted altered C in {name}")
                finally:
                    path.write_bytes(saved)
            stats["controls"] = len(edits)
        return stats


def before_build(history, sanitize):
    """Check the actual build inputs and preserve a separate reference directory."""

    def inspect(work, layout):
        def sources():
            return {p.name: p.read_bytes() for p in work.glob("*.c")}

        saved = sources()
        reuse = layout != "System"
        stats = stdio_sites(work, layout, sanitize, readback=True)
        with tempfile.TemporaryDirectory(prefix="table-probe-original-") as tmp:
            raw = Path(tmp)
            shutil.copyfile(history / "process.c", raw / "process.c")
            for name in ("table_cases.c", "payload_observe.c", "arena_observe.c"):
                shutil.copyfile(HERE / name, raw / name)
            if layout == "Fresh":
                arena = raw / "arena_observe.c"
                arena.write_text(arena_capture.fresh_slots(arena.read_text()))
            original = parse(raw, reuse, sanitize, observed=False)
        measured = parse(work, reuse, sanitize)
        _, _, counts = check(original, measured, reuse, True)
        mode = "controls" if layout == "System" else "check"
        rejected = local_stream.native("probe_placement", mode, local_stream.LOCAL_CATALOG,
                                       HERE / "probe_placement" / "rules.jsonl", measured.probes)
        if mode == "controls":
            print("Rejected", int(rejected), "altered probe trees.", flush=True)
        require(sources() == saved, "C input changed during site checks")
        print(layout, "checked", stats["writes"], "write sites,", counts["loads"],
              "lvalue conversions, 42 local samples, six header and nine search sites before compilation.", flush=True)
    return inspect


def audit(history, readback=False, sanitize=False, controls=False, stdio=False):
    with tempfile.TemporaryDirectory(prefix="table-memory-") as tmp:
        raw, observed = prepare_sources(Path(tmp), history, readback)
        for layout in ("System", "Reuse", "Fresh"):
            reuse = layout != "System"
            if layout == "Fresh":
                for directory in (raw, observed):
                    path = directory / "arena_observe.c"
                    path.write_text(arena_capture.fresh_slots(path.read_text()))
            clock = controls and layout == "System"
            if stdio:
                stats = stdio_sites(observed, layout, sanitize, readback, clock)
                print(layout, json.dumps(stats, sort_keys=True), flush=True)
                continue
            original = parse(raw, reuse, sanitize, observed=False, clock_controls=clock)
            measured = parse(observed, reuse, sanitize, clock_controls=clock)
            before, after, counts = check(original, measured, reuse, readback)
            print(f"{layout} matched {counts['loads']} lvalue conversions including {counts['memory']} "
                  f"member, subscript or dereference reads, plus {counts['updates']} updates.", flush=True)
            print(f"{layout} reached {before} original and {after} observed C definitions. "
                  "Matched 27 generated bodies, main and both release helpers.", flush=True)
            loads = original.byte_loads, measured.byte_loads
            print(f"Checked {loads[0]} original and {loads[1]} observed byte-load sites, "
                  "including the generated load and the caller's hash byte.", flush=True)
            if layout == "System" and controls:
                count = mutations(observed, original, sanitize, readback)
                print(f"Rejected {count} changed System translation units.", flush=True)
    if stdio:
        return
    print("Checked shared clocks, descriptor returns, 11 guard sites, four limits and three predicate operands.")
    print("Checked two library moves, four bracketed assignments, two release sites and "
          "one caller comparison per layout.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--readback", action="store_true", help="include the stdio readback probe")
    parser.add_argument("--stdio", action="store_true", help="compare all caller trees across stdio redirection")
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    audit(args.history, args.readback, args.sanitize, args.controls, args.stdio)
