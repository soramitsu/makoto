"""Regenerate every saved-canary proof and its linked normal-branch theorem."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_closed import abi_layout, closed_theorem, execute
from core_expr import Terms, boolean
from core_stack import StackPointer, stack_read
from release.composition import FixtureDomains
from macho import Image, PIN, annotate, linkage, require, words
from norito import sha, write_json
from core_binding import (
    encoded,
    failure_flow,
    run_checker,
    compile_guard_module,
    guard_site,
)

GROUPS = {key: tuple(row) for key, *row in json.loads((HERE / "guard_bodies/groups.json").read_bytes())}


class ChangedSlot(Exception):
    """Stop the independent evaluator at the altered indirect return."""


class UnitObserver(FixtureDomains):
    """Capture fetch ancestry and ABI arguments from the forked evaluator."""
    def __init__(self, core, image, t, names, start, raw, stop=None):
        super().__init__(core, image, t, names, start, raw)
        self.steps, self.visits, self.loans = [], {}, {}
        self.stop = stop

    def step(self, word, regs, get, put):
        rn = word >> 5 & 31
        base = StackPointer(0) if rn == 31 else regs.get(rn)
        # Forks copy regs. Each child refers to the exact preceding fetch.
        self.steps.append([regs.get("guardStep", 0), word, len(regs.get(-3, ())),
                           base.offset if isinstance(base, StackPointer) else None])
        regs["guardStep"] = len(self.steps)
        return super().step(word, regs, get, put)

    def invoke(self, dest, regs, get):
        pc = self.site(dest)
        cache = dest == self.cache_entry
        callee = dest
        if cache:
            callee, = [a for a, (name, _) in self.entries.items() if name == "literal::format"]
        name, fn = self.entries[callee]
        self.visits.setdefault((pc, dest), []).append([regs["guardStep"], len(regs[-3])])
        loans = self.loans.setdefault((pc, dest), set())

        def add(pointer, size, label):
            require(isinstance(pointer, StackPointer), "mutable loan lacks a private stack base")
            if (pc, label) == self.stop:
                raise ChangedSlot(pointer.offset, size)
            loans.add((label, pointer.offset, size))

        reg = 0
        for param in fn["params"]:
            mode, index = param["mode"], param["local"]
            if mode == "Ghost":
                continue
            ty = fn["locals"][index]["ty"]
            if isinstance(ty, dict) and "Slice" in ty:
                if mode == "RefMut":
                    desc = regs[reg].offset
                    size = stack_read(self.t, regs, desc+8, 64).literal
                    require(isinstance(size, int), "unbounded mutable slice")
                    add(stack_read(self.t, regs, desc, 64), size, f"X{reg} mutable slice")
                else:
                    require(mode == "Ref", "unexpected slice ABI")
                reg += 1
            else:
                layout = abi_layout(self.core, ty)
                if mode == "RefMut" or mode == "Value" and layout.size > 16:
                    add(regs[reg], layout.size, f"X{reg} writable object")
                reg += 1 if mode != "Value" or layout.size > 16 else (layout.size+7)//8
        result = abi_layout(self.core, fn["ret"])
        if result.size > 16:
            add(regs[8], result.size, "X8 indirect result")
        if cache:
            for r in (3, 4):
                add(regs[r], 2, f"X{r} literal cache")
        return super().invoke(dest, regs, get)


def unit_steps(image, core, names, base, raw, stop=None):
    t = Terms()
    t.concrete_stack = True
    observer = UnitObserver(core, image, t, names, base, raw, stop)
    paths, excluded = execute(raw, {}, t, boolean(True), 1, True, base, image, calls=observer)
    require(paths and not excluded, f"incomplete fixture execution: {excluded}")
    total, _ = t.outcomes(paths, 1)
    return observer, closed_theorem(t, f"complete{base}", total)


def unit_control(image, core, names, raw, site, observer):
    # Repeat the existing hidden-return control on the same symbolic machine.
    label = "X8 indirect result"
    pc, dest = next(key for key, loans in sorted(observer.loans.items())
                    if any(kind == label for kind, _, _ in loans))
    start, ws = site["start"], words(raw)
    index = (pc-start)//4
    setup = next(i for i in range(index-1, -1, -1) if ws[i] & 0xffc003ff == 0xd10003a8)
    modified = (ws[setup] & ~(4095 << 10)) | (-site["fp_offset"] << 10)
    data = bytearray(raw)
    struct.pack_into("<I", data, 4*setup, modified)
    try:
        unit_steps(image, core, names, start, bytes(data), (pc, label))
    except ChangedSlot as changed:
        offset, size = changed.args
        return [setup, modified, pc, dest, offset, size]
    raise ValueError("missing hidden-return control")


def unit_observations(image, core):
    imports, probes = linkage(image)
    terminal, = [a for a, name in imports.items() if name == "___stack_chk_fail"]
    got, = [a for a, symbol in image.bind_names.items() if symbol == ("___stack_chk_guard", 1, 0)]
    names = {"::".join(fn["name"][k] for k in ("module", "name")) for fn in core["fns"]}
    rows, body = [], bytearray()
    for fid, (base, raw) in image.core_entries(core).items():
        fn = core["fns"][fid]
        if fn["name"]["module"] not in {"literal", "payload", "simdutf8"} or not fn["test"]:
            continue
        ws = words(raw)
        depths, _ = annotate(base, ws, set(image.starts), imports, probes)
        guard = guard_site(image, base, ws, depths, terminal, got)
        if not guard:
            continue
        require(fn["ret"] == "Unit" and not any(fn[k] for k in ("params", "requires", "effects")),
                "guarded Unit fixture must have a closed domain")
        name = "::".join(fn["name"][k] for k in ("module", "name"))
        trace, whole = unit_steps(image, core, names, base, raw)
        calls = [[pc, dest, trace.entries[dest][0] if dest != trace.cache_entry else trace.cache_symbol,
                  trace.visits[pc, dest], sorted(loans)] for (pc, dest), loans in sorted(trace.loans.items())]
        control = None
        if name == "literal::literal_spelling_and_invalid_text":
            control = unit_control(image, core, names, raw, guard, trace)
        body.extend(raw)
        rows.append([name, fid, base, len(body), max(depths), guard["frameDepth"],
                     guard["frameDepth"]-guard["fp_offset"], guard["save"], guard["branch"],
                     guard["failure"], trace.steps, calls, whole, control])
    return rows, body


def initial_guards(image, core, out):
    """Collect Core/linked executions for the native constructor write check."""
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    imports, probes = linkage(image)
    terminal, = [pc for pc, name in imports.items() if name == "___stack_chk_fail"]
    cookie, = [pc for pc, bind in image.bind_names.items() if bind == ("___stack_chk_guard", 1, 0)]
    program = encoded(core)
    ranges = run_checker("image", ["ranges"], [image.data, program])
    index = run_checker("image", ["index"], [image.data])
    observations = json.loads(run_checker("initial_effects", ["samples"], [image.data, program, ranges, index]))
    rows, body = [], bytearray()
    for fid, (base, raw) in image.core_entries(core).items():
        fn = core["fns"][fid]
        name = fn["name"]["module"]
        if name not in ("sha2", "sha512") or fn["name"]["name"] != "new":
            continue
        code = words(raw)
        depths, _ = annotate(base, code, set(image.starts), imports, probes)
        site = guard_site(image, base, code, depths, terminal, cookie)
        samples = observations[name]
        rows.append(dict(name=name, start=base, size=len(raw), depths=depths, site=site, samples=samples))
        body.extend(raw)
    templates = [HERE / "guard_indirect_final.lean.inc", HERE / "guard_indirect_init.lean.inc"]
    templates.extend(HERE / "guard_writes" / name for name in (
        "Constructor.lean.inc", "Mutation.lean.inc", "Report.json.in", "Mutation.json.in"))
    source, entries = json.loads(run_checker("release/guard_writes", [], [encoded(rows), body], trailing=templates))
    digest = compile_guard(out, "InitialGuard", source, [out])
    report = dict(image_sha256=sha(image.data), proposal_sha256=digest, entries=entries,
                  assumptions=["declared hidden result storage is valid and disjoint from the private stack"])
    write_json(out / "initial-guards.json", report)
    return report


def unit_guards(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    rows, body = unit_observations(image, core)
    templates = [HERE/"guard_indirect.lean.inc", HERE/"guard_indirect_unit.lean.inc"]
    report, source = json.loads(run_checker("release/guard_units", [], [encoded(rows), body], trailing=templates))
    path = out/"UnitGuardWrites.lean"
    path.write_text(source)
    compile_guard_module(path, out)
    report.update(image_sha256=sha(image.data), lean_sha256=sha(path.read_bytes()))
    write_json(out/"unit-guards.json", report)
    return report


def frame_guards(image, core, out):
    """Replay closed frame caller traces and the altered Header result slot."""
    from core_binding import CRC_HELPER as HELPER
    from core_binding import closed_inputs

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    entries = image.core_entries(core)
    ids = {pc: core["fns"][i]["name"]["name"] for i, (pc, _) in entries.items()
           if core["fns"][i]["name"]["module"] == "frame"}
    ids[image.address(HELPER)] = "crc"
    inputs = closed_inputs(image, core)
    imports, probes = linkage(image)
    terminal, = [pc for pc, symbol in imports.items() if symbol == "___stack_chk_fail"]
    cookie, = [pc for pc, symbol in image.bind_names.items() if symbol == ("___stack_chk_guard", 1, 0)]
    header = ["import Lean", "set_option linter.unusedVariables false", "set_option maxRecDepth 16384",
              (HERE / "guard_indirect.lean.inc").read_text(), "open Norito.Release.GuardWrites"]
    source = ["\n".join(header) + "\n"]
    files = ("Frame.lean.inc", "Frame.json.in", "FrameMutation.lean.inc", "FrameMutation.json.in")
    templates = [HERE / "guard_units" / name for name in files]
    rows = []
    mutation = tail = None
    for fid, (start, raw) in entries.items():
        fn = core["fns"][fid]
        if not fn["test"] or fn["name"]["module"] != "frame":
            continue
        require(fn["ret"] == "Unit" and not any(fn[k] for k in ("params", "effects", "requires")), "open frame fixture")
        code = words(raw)
        depths, _ = annotate(start, code, set(image.starts), imports, probes)
        site = guard_site(image, start, code, depths, terminal, cookie)
        if site is None:
            require(ids[start] == "segmented_checksum_has_identical_crc_across_each_join"
                    and code == [0x52800000, 0xd65f03c0], "unrecognized unguarded frame fixture")
            continue
        site["allocation"] = max(depths)
        request = dict(fid=fid, site=site)
        trace = json.loads(run_checker("frame_closed", ["guard"], [*inputs, encoded(request)]))
        symbol = site["symbol"]
        require(image.symbol(symbol) == (start, raw), "frame caller bytes disagree with linked symbol")
        source.append(trace.pop("unit") + "\n")
        data = dict(name="frame::" + ids[start], **request, **trace)
        text, row, control = json.loads(run_checker("release/guard_units", ["frame"], [encoded(data), raw],
                                                    trailing=templates))
        source.append(text)
        rows.append(row)
        if control is not None:
            require(mutation is None, "duplicate frame control")
            mutation, tail = control
            offset = mutation["pc"] - start
            require(0 <= offset <= len(raw)-4 and struct.unpack_from("<I", raw, offset)[0] == mutation["original"],
                    "frame control instruction changed")
            request["mutation"] = mutation
            rejection = run_checker("frame_closed", ["guard"], [*inputs, encoded(request)]).decode()
            require("callee inspect_header" in rejection, "wrong frame control rejection")
            mutation["reason"] = rejection
    require(len(rows) == 5 + int("inspect_header_bounded" in ids.values()) and tail is not None,
            "missing frame canary evidence")
    digest = compile_guard(out, "FrameGuardEffects", "".join(source) + tail, [out])
    report = dict(image_sha256=sha(image.data), proposal_sha256=digest, entries=rows, mutation=mutation,
                  assumptions=["valid private stack, stable process guard, returning Darwin ABI",
                               "above incoming SP, certified frame callees confine writes to their exclusive buffer or hidden result; CRC with null output is read-only"])
    write_json(out / "frame-guards.json", report)
    return report


def sha_fixture_guards(image, core, out):
    """Trace the closed SHA callers and replay the private store and call proofs."""
    from macho import observe_fixture

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    entries = image.core_entries(core)
    names = {pc: "::".join(core["fns"][i]["name"][k] for k in ("module", "name"))
             for i, (pc, _) in entries.items()}
    imports, probes = linkage(image)
    terminal, = [pc for pc, name in imports.items() if name == "___stack_chk_fail"]
    cookie, = [pc for pc, name in image.bind_names.items() if name == ("___stack_chk_guard", 1, 0)]
    header = ["import Lean", "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
              (HERE / "guard_indirect.lean.inc").read_text(), (HERE / "guard_indirect_unit.lean.inc").read_text(),
              (HERE / "guard_indirect_sha_fixtures.lean.inc").read_text(),
              "open Norito.Release.GuardWrites Norito.Release.UnitGuards Norito.Release.ShaFixtureGuards"]
    source = ["\n".join(header) + "\n"]
    files = ("Closed.lean.inc", "Closed.json.in", "ClosedMutation.lean.inc", "ClosedMutation.json.in")
    templates = [HERE / "guard_units" / name for name in files]
    rows = []
    mutation = tail = None
    for fid, (start, raw) in entries.items():
        fn = core["fns"][fid]
        if not fn["test"] or fn["name"]["module"] not in ("sha2", "sha512", "sha256"):
            continue
        require(fn["ret"] == "Unit" and not any(fn[k] for k in ("params", "effects", "requires")), "open SHA fixture")
        code = words(raw)
        depths, _ = annotate(start, code, set(image.starts), imports, probes)
        depth = max(depths)
        site = guard_site(image, start, code, depths, terminal, cookie)
        if site is None:
            require(names[start] == "sha512::update_prefix_respects_extent_and_preserves_state_on_refusal"
                    and code == [0x52800000, 0xd65f03c0], "unrecognized unguarded SHA fixture")
            continue
        trace = json.loads(observe_fixture(image, core, "guard", fid, start, raw, imports, site=site, depth=depth))
        data = dict(fid=fid, name=names[start], frame=depth, site=site, **trace)
        text, row, control = json.loads(run_checker("release/guard_units", ["sha"], [encoded(data), raw],
                                                    trailing=templates))
        source.append(text)
        rows.append(row)
        if control is not None:
            require(mutation is None, "duplicate SHA fixture control")
            mutation, tail = control
            offset = mutation["pc"] - start
            require(0 <= offset <= len(raw)-4 and struct.unpack_from("<I", raw, offset)[0] == mutation["original"],
                    "SHA fixture control instruction changed")
            changed = bytearray(raw)
            struct.pack_into("<I", changed, offset, mutation["mutated"])
            mutation["error"] = observe_fixture(image, core, "overlap", fid, start, changed, imports,
                                                site=site, depth=depth).decode()
            require("X8 indirect result" in mutation["error"], "wrong mutation rejection")
    require(len(rows) == 6 and tail is not None, "missing SHA/schema proof")
    path = out / "ShaFixtureGuards.lean"
    path.write_text("".join(source) + tail)
    compile_guard_module(path, out)
    report = dict(image_sha256=sha(image.data), entries=rows, mutation=mutation, lean_sha256=sha(path.read_bytes()),
                  assumptions=["valid private Darwin stack and stable process guard",
                               "total certified SHA/schema callees confine caller-visible writes to their declared mutable regions",
                               "AArch64 symbolic executor for the closed aggregate and fixed-array ABI"])
    write_json(out / "sha-fixture-guards.json", report)
    return report


def text_guards(image, core, out):
    """Compose the independently replayed Text object and closed-call domains."""
    from release.composition import TEXT_FIXTURE, text_domains
    from native_suite import text_object

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    text_object(image, core, out / "object", release=True)
    domain = text_domains(image, core, out / "domains")
    require(domain["image_sha256"] == sha(image.data), "Text fixture proof used another binary")
    named = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): entry
             for i, entry in image.core_entries(core).items()}
    imports, probes = linkage(image)
    terminal, = [pc for pc, symbol in imports.items() if symbol == "___stack_chk_fail"]
    cookie, = [pc for pc, symbol in image.bind_names.items() if symbol == ("___stack_chk_guard", 1, 0)]
    header = ["import TextObjectCandidate", "import TextFixtureDomains", "set_option linter.unusedVariables false",
              (HERE / "guard_indirect_final.lean.inc").read_text(), (HERE / "guard_indirect_text.lean.inc").read_text(),
              "open Norito.Release.TextGuard Norito.Release.FinalGuard"]
    source = ["\n".join(header) + "\n"]
    templates = [HERE / "guard_windows" / name for name in ("Text.lean.inc", "TextFixture.lean.inc", "Text.json.in")]
    rows = []
    for name in ("text::empty", TEXT_FIXTURE):
        start, raw = named[name]
        code = words(raw)
        depths, _ = annotate(start, code, set(image.starts), imports, probes)
        site = guard_site(image, start, code, depths, terminal, cookie)
        require(site is not None, "missing Text guard")
        data = dict(name=name, depths=depths, site=site, memcpy=[pc for pc, s in imports.items() if s == "_memcpy"],
                    sites=domain["sites"], memory_sites=domain["memory_sites"])
        text, row = json.loads(run_checker("release/guard_windows", ["text"], [encoded(data), raw], trailing=templates))
        source.append(text)
        rows.append(row)
    paths = [out, out / "domains", out / "object", PIN / ".lake/build/lib/lean"]
    digest = compile_guard(out, "TextGuard", "".join(source), paths)
    report = dict(image_sha256=sha(image.data), source_sha256=digest, entries=rows,
                  assumptions=["Darwin writable private stack and valid disjoint hidden Text result; bound memcpy, validator and writer footprints"])
    write_json(out / "text-guards.json", report)
    return report


def write_windows(image, core, out, finalizer):
    """Observe the linked stores and replay the generated private and output range proofs."""
    from macho import observe_digest, observe_final

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    names = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): (i, pc, raw)
             for i, (pc, raw) in image.core_entries(core).items()}
    imports, probes = linkage(image)
    cookie, = [a for a, v in image.bind_names.items() if v == ("___stack_chk_guard", 1, 0)]
    terminal, = [a for a, v in imports.items() if v == "___stack_chk_fail"]
    folder = HERE / "guard_windows"
    header = ["import Lean", "set_option linter.unusedVariables false", (HERE / "guard_indirect_final.lean.inc").read_text(),
              "open Norito.Release.FinalGuard"]
    if finalizer:
        routines = ("sha2::finalize", "sha512::finalize")
        files = ("Final.lean.inc", "Final.json.in", "Padding.lean.inc", "ZeroControl.lean.inc")
        mode, module = "final", "FinalGuard"
    else:
        routines = ("sha2::digest", "sha2::digest224", "sha512::digest", "sha256::schema_hash")
        files = ("Digest.lean.inc", "Digest.json.in", "Output.lean.inc", "Private.lean.inc", "LoanControl.lean.inc")
        header.append((folder / "Mask.lean.inc").read_text().rstrip("\n"))
        mode, module = "digest", "GuardDigest"
    source = ["\n".join(header) + "\n"]
    entries, controls = [], []
    for full in routines:
        fid, start, raw = names[full]
        wide = full.startswith("sha512::")
        width = 128 if wide else 64
        family = "sha512" if wide else "sha2"
        compressor = names[family + "::compress"][1]
        code = words(raw)
        depths, _ = annotate(start, code, set(image.starts), imports, probes)
        depth = max(depths)
        site = guard_site(image, start, code, depths, terminal, cookie)
        require(site is not None, "missing SHA guard")
        if finalizer:
            observed = json.loads(observe_final(image, "guard", (start, raw), compressor, width, imports, site))
        else:
            observed = json.loads(observe_digest(image, core, "guard", fid, start, raw, imports, site, depth))
        cases, seen = observed["cases"], observed["seen"]
        data = dict(name=full, depth=depth, site=site, fid=fid, cases=cases, seen=sorted(seen),
                    zeros=[p for p, symbol in imports.items() if symbol == "_bzero"])
        text, entry, control = json.loads(run_checker("release/guard_windows", [mode], [encoded(data), raw],
                                                      trailing=[folder / filename for filename in files]))
        source.append(text)
        entries.append(entry)
        if control is not None:
            offset = control["pc"] - start
            require(0 <= offset <= len(raw) - 4 and struct.unpack_from("<I", raw, offset)[0] == control["original"],
                    "SHA control instruction changed")
            altered = bytearray(raw)
            struct.pack_into("<I", altered, offset, control["changed"])
            if finalizer:
                control["reason"] = observe_final(image, "overlap", (start, altered), compressor, width,
                                                  imports, site).decode()
            else:
                control["reason"] = observe_digest(image, core, "overlap", fid, start, altered,
                                                   imports, site, depth).decode()
            controls.append(control)
        if not finalizer:
            entry["mutation"] = control
    require(len(controls) == 1, "missing SHA write control")
    path = out / (module + ".lean")
    path.write_text("".join(source))
    compile_guard_module(path, out)
    report = dict(image_sha256=sha(image.data), entries=entries)
    if finalizer:
        report.update(proposal_sha256=sha(path.read_bytes()), mutation=controls[0],
                      assumptions=["Darwin private stack and declared result are disjoint and valid",
                                   "Darwin bzero writes within its argument range; certified compressors write state and private stack"])
    else:
        report.update(source_sha256=sha(path.read_bytes()),
                      assumptions=["private stack, valid ABI input/output and known compressor/finalizer writable regions"])
    write_json(out / (mode + "-guards.json"), report)
    return report


def final_guards(image, core, out):
    return write_windows(image, core, out, True)


def digest_guards(image, core, out):
    return write_windows(image, core, out, False)


def update_packet(rows, site, raw):
    folder = HERE / "guard_writes"
    files = ("Guarded.lean.inc", "Overlap.lean.inc", "Indexed.lean.inc", "Wider.lean.inc",
             "Context.lean.inc", "Inventory.lean.inc", "Site.json.in", "Update.json.in", "Overlap.json.in")
    metadata = encoded(dict(rows=rows, site=site))
    return json.loads(run_checker("release/guard_writes", ["updates"], [metadata, raw],
                                  trailing=[folder / name for name in files]))


def update_guards(image, core, out):
    """Replay the compression and stream observers against the same linked loan proofs."""
    from macho import check_compression, check_update
    from native_suite import checker_sources
    from release import sha_stream_bounds

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    loans = sha_stream_bounds.stack_loans(image, core, out)
    require(loans["image_sha256"] == sha(image.data) and loans["sorted_core_json_sha256"] == sha(encoded(core)),
            "SHA loan evidence identity mismatch")
    compressors = check_compression(image, core, out / "compression")
    traces = check_update(image, core, out / "updates")
    names = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): pc
             for i, (pc, _) in image.core_entries(core).items()}
    groups = {}
    for row in loans["sites"]:
        groups.setdefault(names[row["caller"]], []).append(row)
    imports, probes = linkage(image)
    terminal, = [pc for pc, name in imports.items() if name == "___stack_chk_fail"]
    got, = [pc for pc, symbol in image.bind_names.items() if symbol == ("___stack_chk_guard", 1, 0)]
    for model, lines in (
        ("GuardModel", ["import Flow", (HERE / "guards.lean.inc").read_text()]),
        ("GuardShaModel", ["import ShaLoans", "import GuardModel", (HERE / "guard_indirect_sha.lean.inc").read_text()]),
    ):
        file = out / (model + ".lean")
        file.write_text("\n".join(lines) + "\n")
        compile_guard_module(file, out)
    sites, updates, overlap = [], [], []
    for start, rows in groups.items():
        raw = image._function_bytes(start)
        code = words(raw)
        depths, _ = annotate(start, code, set(image.starts), imports, probes)
        site = guard_site(image, start, code, depths, terminal, got)
        require(site is not None, "SHA caller is missing a decoded guard")
        text, calls, update, control = update_packet(rows, site, raw)
        module = out / f"GuardShaAt{start}.lean"
        module.write_text(text)
        compile_guard_module(module, out)
        sites.extend(calls)
        if update is not None:
            updates.append(update)
        if control is not None:
            overlap.append(control)
    expected = {"sha2::update", "sha512::update"} | ({"sha512::update_prefix"} & names.keys())
    require({row["routine"] for row in updates} == expected and len(overlap) == 1 and len(sites) == len(loans["sites"]),
            "missing guarded update or overlap check")
    files = (Path(__file__), HERE / "guard_indirect_sha.lean.inc", HERE / "failure_flow.sh", HERE / "guards.lean.inc",
             HERE.parent / "core_binding.py", HERE / "guard_observer/compile.sh",
             HERE / "sha_stream_bounds.py", HERE / "compose_sha.lean.inc", HERE.parent / "macho.py",
             HERE.parent / "core_axioms.lean.inc", HERE.parent / "ShaUpdate.lean")
    inputs = {p.name: sha(p.read_bytes()) for p in files}
    compression = HERE.parent / "compression"
    updates_dir = HERE.parent / "update_effects"
    sources = [*checker_sources(compression), compression / "check.sh", compression / "Prelude.lean.inc",
               *checker_sources(updates_dir), updates_dir / "check.sh", *checker_sources(HERE.parent / "core_tables")]
    inputs.update({str(p.relative_to(HERE.parent)): sha(p.read_bytes()) for p in sources})
    for folder in (HERE / "sha_loans", HERE / "guard_writes", HERE / "guard_observer"):
        sources = [*checker_sources(folder), *folder.glob("*.lean.inc"), *folder.glob("*.json.in")]
        inputs.update({str(p.relative_to(HERE)): sha(p.read_bytes()) for p in sources})
    report = {
        "image_sha256": sha(image.data), "sites": sites, "updates": updates,
        "compressor_footprint_traces": compressors, "update_traces": traces,
        "linked_words_scanned": loans["linked_instructions_checked_for_incoming_calls"],
        "overlap_controls": overlap, "input_hashes": inputs,
        "assumptions": ["valid aligned private Darwin stacks, writable context disjoint from that stack",
                        "AArch64 instruction models, SHA symbolic memory lifter and Darwin call ABI"],
        "property": "Every compressor's caller-visible mutable state and private stack preserve its caller's eight saved "
                    "guard bytes. Every indexed block store and context write in either guarded update preserves the guard.",
    }
    write_json(out / "sha-guard.json", report)
    return report


def compile_guard(out, module, source, search):
    path = out / (module + ".lean")
    path.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
    subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", out,
                    "-o", path.with_suffix(".olean"), path], cwd=PIN, env=env, check=True)
    subprocess.run(["leanchecker", module], cwd=PIN, env=env, check=True)
    return sha(path.read_bytes())


def run(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    families = {
        "frame": frame_guards, "init": initial_guards,
        "final": final_guards, "digest": digest_guards,
        "text": text_guards, "update": update_guards,
        "sha_fixtures": sha_fixture_guards, "units": unit_guards,
    }
    require(families.keys() == GROUPS.keys(), "missing guard proof family")
    with tempfile.TemporaryDirectory(dir=out, prefix=".checking-") as temp:
        stage = Path(temp)/"proofs"
        stage.mkdir()
        groups = {name: stage/name for name in families}
        with ThreadPoolExecutor(max_workers=3) as pool:
            jobs = [pool.submit(verify, image, core, groups[name]) for name,verify in families.items()]
            reload = pool.submit(failure_flow, "reload", image, core, stage/"reload")
            for job in jobs:
                job.result()
            reload.result()
        bodies = failure_flow("bodies", image, core, stage/"bodies", stage)
        branches = failure_flow("normal", image, core, stage/"normal", stage)
        require(bodies["image_sha256"] == branches["image_sha256"] == sha(image.data), "mixed guard images")
        index = {(r["name"],r["check"]) for r in bodies["entries"]}
        require(index == {(r["name"],r["check"]) for r in branches["entries"]}, "unmatched guard epilogues")
        archive = Path(tempfile.mkdtemp(dir=out,prefix="proofs-"))
        report = {
            "proof_directory":archive.name, "image_sha256":bodies["image_sha256"],
            "guarded_routines":len(index), "linked_instructions":bodies["linked_words"],
            "body_claims":bodies["body_claims"], "inventory_claims":bodies["inventory_claims"],
            "normal_branch_variants":sum(len(r["theorems"]) for r in branches["entries"]),
            "assumptions":branches["assumptions"],
        }
        write_json(stage/"guards.json",report)
        stage.replace(archive)
        write_json(out/"guards.json",report)
    return report


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("image","core","out"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--mode", choices=("package", "reload", "normal", "bodies", "units", "initial", "updates", "final", "digest", "sha-fixtures", "text", "frame"), default="package")
    parser.add_argument("--proofs", type=Path, help="proof directory containing reload and the eight body groups")
    args=parser.parse_args()
    if bool(args.proofs) != (args.mode in ("normal", "bodies")):
        parser.error("--proofs is required only with --mode normal or bodies")
    inputs = Image(args.image), json.loads(args.core.read_bytes()), args.out
    if args.mode == "frame":
        report = frame_guards(*inputs)
        print(f"Checked {len(report['entries'])} closed frame fixtures")
    elif args.mode == "text":
        report = text_guards(*inputs)
        print(f"Checked {len(report['entries'])} guarded Text entries")
    elif args.mode == "sha-fixtures":
        report = sha_fixture_guards(*inputs)
        print(f"Checked {len(report['entries'])} guarded SHA fixtures")
    elif args.mode in ("final", "digest"):
        report = write_windows(*inputs, finalizer=args.mode == "final")
        print(f"Checked {len(report['entries'])} guarded routines")
    elif args.mode == "updates":
        report = update_guards(*inputs)
        print(f"Checked {len(report['sites'])} guarded compressor calls and {len(report['updates'])} updates")
    elif args.mode == "initial":
        print(len(initial_guards(*inputs)["entries"]), "constructors protected")
    elif args.mode == "units":
        report = unit_guards(*inputs)
        print(f"Checked {len(report['entries'])} closed guard fixtures")
    elif args.mode == "normal":
        print(len(failure_flow("normal", *inputs, args.proofs)["entries"]), "complete normal guard checks")
    elif args.mode == "bodies":
        print(len(failure_flow("bodies", *inputs, args.proofs)["entries"]), "verified guarded routines")
    elif args.mode == "reload":
        print(len(failure_flow("reload", *inputs)["entries"]), "epilogues connected")
    else:
        result = run(*inputs)
        print(f"Proved the normal guard exit of all {result['guarded_routines']} guarded routines")
