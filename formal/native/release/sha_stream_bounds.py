"""Compose actual ARM64 SHA byte phases with their compression routines' instruction bounds."""

import argparse
from copy import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from macho import Image, PIN, linkage, require
from norito import sha, write_json
from release.acyclic_progress import lean_module


def proposal(mode, metadata, body, model, *files, extra=()):
    templates = [(HERE / "sha_ranks" / name).read_bytes() for name in files]
    inputs = [encoded(metadata), body, model, *templates, *extra]
    return json.loads(run_checker("release/sha_ranks", [mode], inputs))


def common_module(out):
    text = "import Flow\n" + (HERE / "compose_sha.lean.inc").read_text()
    (out / "ShaLoans.lean").write_text(text)
    env = dict(os.environ, LEAN_PATH=str(out))

    def compile_module(module, path):
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", path.parent,
                        "-o", out / (module + ".olean"), path], cwd=PIN, env=env, check=True)
        subprocess.run(["leanchecker", module], cwd=PIN, env=env, check=True)

    compile_module("Flow", HERE.parent / "Flow.lean")
    compile_module("ShaLoans", out / "ShaLoans.lean")
    return compile_module


def compressors(image, core):
    result = {}
    for fid, (start, _) in image.core_entries(core).items():
        fn = core["fns"][fid]
        mod, name = fn["name"]["module"], fn["name"]["name"]
        if mod not in ("sha2", "sha512") or name != "compress":
            continue
        bits = 32 if mod == "sha2" else 64
        state, block = (local["ty"] for local in fn["locals"][:2])
        require(not fn["requires"] and not fn["effects"] and fn["ret"] == "Unit"
                and fn["params"] == [{"local": 0, "mode": "RefMut"}, {"local": 1, "mode": "Ref"}]
                and state == {"Array": [{"Int": f"U{bits}"}, 8]}
                and block == {"Array": [{"Int": "U8"}, 2*bits]}, "changed SHA compressor domain")
        result[start] = (mod, bits)
    require(len(result) == 2, "expected both SHA compressors")
    return result


def loan_targets(targets):
    return [[pc, bits] for pc, (_, bits) in sorted(targets.items())]


def caller_loans(start, raw, name, depths, calls, constants, targets):
    data = dict(start=start, name=name, depths=depths, calls=calls, targets=loan_targets(targets), constants=constants)
    files = ("Caller.lean.inc", "Call.lean.inc", "Mutations.lean.inc", "Call.json.in")
    templates = [HERE / "sha_loans" / filename for filename in files]
    return json.loads(run_checker("release/sha_loans", ["caller"], [encoded(data), raw], trailing=templates))


def linked_text(image):
    units, body = [], bytearray()
    for pc in image.starts:
        raw = image._function_bytes(pc)
        units.append((pc, len(raw)))
        body.extend(raw)
    return units, body


def source_domains(core):
    accepted = run_checker("release/sha_loans", ["abi"], [encoded(core)], trailing=[HERE / "sha_loans/Abi.json.in"])
    require(accepted == b"true", "changed SHA call signature")


def domain_inputs(image, core):
    from sha_digest import observe_sha_domains

    source_domains(core)
    records, incoming, names = observe_sha_domains(image, core)
    source, props = json.loads(run_checker("release/sha_loans", ["domains"], [encoded(records)]))
    require(len(props) == len(records), "incomplete SHA call domains")
    return records, incoming, names, source, props


def domain_controls(image, core, controls):
    """Apply each proposed change to an independent copy and reobserve the caller."""
    from sha_digest import observe_sha_domains

    require(len(controls) == 4, "incomplete SHA domain controls")
    alias = None
    for test in controls:
        addr = test["address"]
        offset = image.text.offset + addr - image.text.addr
        data = bytearray(image.data)
        require(int.from_bytes(data[offset:offset+4], "little") == test["from"], "SHA control instruction changed")
        data[offset:offset+4] = test["to"].to_bytes(4, "little")
        mutant = copy(image)
        mutant.data = bytes(data)
        if test["rejected"] == "output overlaps context":
            # This mutant satisfies all individual range and alignment constraints.
            # Its rejection needs the arithmetic contradiction replayed by Lean.
            require(alias is None, "duplicate alias control")
            records, _, _ = observe_sha_domains(mutant, core)
            case, = [r for r in records if r[0] == addr + 4]
            alias = run_checker("release/sha_loans", ["alias"], [encoded(case[-1])])
        else:
            try:
                observe_sha_domains(mutant, core)
            except ValueError as err:
                require(str(err) == test["rejected"], f"unrelated SHA domain failure at {addr:#x}: {err}")
            else:
                raise ValueError(f"SHA domain mutation survived at {addr:#x}")
    require(alias is not None, "missing alias control")
    return alias


def finalizer_domains(image, core, out):
    """Check finalizer, digest and schema loans and all incoming linked branches."""
    from sha_digest import SHA_TARGETS

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    records, incoming, names, source, _ = domain_inputs(image, core)
    transfers = [[pc, target, caller, names[target]] for pc, (target, caller) in incoming.items()]
    units, body = linked_text(image)
    data = dict(units=units, text_size=image.text.size, incoming=transfers,
                targets=sorted(pc for pc, name in names.items() if name in SHA_TARGETS))
    edges, count, controls = json.loads(run_checker("release/sha_loans", ["transfers"], [encoded(data), body]))
    claims = source.encode() + domain_controls(image, core, controls)
    compile_module = common_module(out)
    for name, text in (("FinalizerDomains", claims), ("FinalizerTransfers", edges.encode())):
        module = out / (name + ".lean")
        module.write_bytes(text)
        compile_module(name, module)
    metadata = dict(image_sha256=sha(image.data), incoming=transfers, controls=controls, count=count, records=records)
    report = json.loads(run_checker("release/sha_loans", ["report"], [encoded(metadata), claims, edges.encode()],
                                    trailing=[HERE / "sha_loans/Report.json.in"]))
    write_json(out / "domains.json", report)
    return report


def stack_loans(image, core, out):
    """Replay the native incoming-call inventory and the corresponding frame proofs."""
    from macho import annotate, literal, words
    from release.acyclic_progress import linked_environment

    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    compile_module = common_module(out)
    names = {pc: "::".join(core["fns"][i]["name"][k] for k in ("module", "name"))
             for i, (pc, _) in image.core_entries(core).items()}
    targets = compressors(image, core)
    units, body = linked_text(image)
    data = dict(units=units, text_size=image.text.size, targets=loan_targets(targets))
    source, groups, scanned = json.loads(run_checker("release/sha_loans", ["scan"], [encoded(data), body]))
    imports, probes = linkage(image)
    env = linked_environment(image)
    constants = "def env : Env := ⟨" + ",".join(literal(env[k]) for k in ("starts", "imports", "stops", "probes")) + "⟩"
    rows, controls = [], []
    for start, calls in groups:
        raw = image._function_bytes(start)
        depths, _ = annotate(start, words(raw), set(image.starts), imports, probes)
        text, sites, mutations = caller_loans(start, raw, names[start], depths, calls, constants, targets)
        module = f"ShaLoansAt{start}"
        path = out / (module + ".lean")
        path.write_text(text)
        compile_module(module, path)
        rows.extend(sites)
        controls.extend(mutations)
    require({row["target"] for row in rows} == set(targets) and len(controls) == 5, "missing SHA evidence")
    inventory = out / "ShaLoanInventory.lean"
    inventory.write_text(source)
    compile_module("ShaLoanInventory", inventory)
    result = {"image_sha256": sha(image.data), "sites": rows, "mutation_controls": controls,
              "linked_instructions_checked_for_incoming_calls": scanned,
              "domain": "valid, aligned Darwin private stack and returning callees preserving X29",
              "property": "state and block addresses form aligned, bounded, nonoverlapping ranges in the caller frame",
              "sorted_core_json_sha256": sha(encoded(core)),
              "lean_sha256": {p.name: sha(p.read_bytes()) for p in sorted(out.glob("*.lean"))}}
    write_json(out / "composition.json", result)
    return result


def rounds(image, core, out, *, modules=("sha2", "sha512")):
    out = Path(out).resolve()
    out.mkdir(exist_ok=True, parents=True)
    units, body = [], bytearray()
    for fid, (pc, raw) in image.core_entries(core).items():
        fn = core["fns"][fid]["name"]
        if fn["name"] == "compress" and fn["module"] in modules:
            units.append(dict(name=fn["module"], pc=pc, size=len(raw)))
            body.extend(raw)
    data = dict(modules=modules, units=units, image_sha256=sha(image.data))
    model = (HERE / "FixedRounds.lean.inc").read_bytes()
    jobs, report = proposal("rounds", data, body, model, "Compressor.lean.inc",
                            "Rounds.json.in", "Compressor.json.in")
    lean_module(out, "FixedRounds", model.decode())
    for module, source in jobs:
        lean_module(out, module, source)
    write_json(out / "fixed-rounds.json", report)
    return report


def loops(image, core, out):
    """Keep the independently checked compressor ABI and all linked words."""
    out = Path(out).resolve()
    out.mkdir(exist_ok=True, parents=True)
    targets = compressors(image, core)
    names = {pc: "::".join(core["fns"][fid]["name"][k] for k in ("module", "name"))
             for fid, (pc, _) in image.core_entries(core).items()}
    units, body = [], bytearray()
    for pc in image.starts:
        raw = image._function_bytes(pc)
        units.append(dict(name=names.get(pc, ""), pc=pc, size=len(raw)))
        body.extend(raw)
    data = dict(units=units, targets=sorted(targets), image_sha256=sha(image.data))
    model = b"import Flow\n" + (HERE / "compose_sha_loops.lean.inc").read_bytes()
    source, report = proposal("loops", data, body, model, "Loop.lean.inc", "Loops.json.in",
                              "Site.json.in", "Forged.lean.inc")
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", HERE.parent,
                    "-o", out / "Flow.olean", HERE.parent / "Flow.lean"], cwd=PIN, env=env, check=True)
    subprocess.run(["leanchecker", "Flow"], cwd=PIN, env=env, check=True)
    lean_module(out, "ShaLoopModel", model.decode(), single_job=True)
    lean_module(out, "ShaStreamLoops", source, single_job=True)
    write_json(out / "loop-progress.json", report)
    return report


def finalize(image, core, out, compressor):
    """The caller supplies the compressor module regenerated for this directory."""
    out = Path(out).resolve()
    fid, = (i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module": "sha2", "name": "finalize"})
    start, body = image.core_entries(core)[fid]
    imports, probes = linkage(image)
    stops = [pc for pc, name in imports.items() if name in ("___stack_chk_fail", "_exit")]
    data = dict(start=start, callee=compressor, image_sha256=sha(image.data),
                imports=sorted(imports), stops=sorted(stops), probes=sorted(probes), starts=sorted(image.starts))
    model = (HERE / "FinalizeProgress.lean.inc").read_bytes()
    linked = image._function_bytes(compressor["pc"]), (out / "CompressorSha2.lean").read_bytes()
    source, report = proposal("final", data, body, model, "Finalize.lean.inc", "Finalize.json.in", extra=linked)
    lean_module(out, "Flow", (HERE.parent / "Flow.lean").read_text())
    lean_module(out, "ControlBounds", (HERE / "ControlBounds.lean.inc").read_text())
    lean_module(out, "FinalizeProgress", source)
    write_json(out / "finalize-progress.json", report)
    return report


def entry_proposal(image, core, streams, finalizer, domains=None):
    """Project the linked caller, compressor and finalizer bytes in stream order."""
    from release.acyclic_progress import linked_environment, routines_by_name

    fingerprint = sha(image.data)
    require(streams["image_sha256"] == finalizer["image_sha256"] == fingerprint, "mixed SHA images")
    functions = routines_by_name(image, core)
    prefix = "sha512::update_prefix" in functions
    if domains is None:
        mode, section = "entries", "Entries"
        names = {"sha2::update", "sha512::update", "sha2::digest", "sha2::digest224", "sha256::schema_hash"}
        if prefix:
            names.add("sha512::update_prefix")
        extra = (HERE / "ShaEntryProgress.lean.inc").read_bytes()
    else:
        mode, section = "digest", "Digest"
        names = {"sha512::digest"}
        extra = domains
    body = bytearray(image._function_bytes(finalizer["pc"]))
    size = len(body)
    units = []
    for site in streams["sites"]:
        if site["caller"] in names:
            pc, raw = functions[site["caller"]]
            callee = image._function_bytes(site["compressor"])
            units.append(dict(site=site, pc=pc, size=len(raw), compressor_size=len(callee)))
            body.extend(raw)
            body.extend(callee)
    data = dict(**linked_environment(image), image_sha256=fingerprint, prefix=prefix,
                units=units, finalizer=finalizer, final_size=size)
    model = (HERE / "sha_ranks" / (section + ".lean.inc")).read_bytes()
    return proposal(mode, data, body, model, "Entry.lean.inc", section + ".json.in", "Entry.json.in", extra=(extra,))


def entries(image, core, out, streams, finalizer):
    out = out.resolve()
    require(sha((out / "ShaStreamCost.lean").read_bytes()) == streams["proof_sha256"] and
            sha((out / "FinalizeProgress.lean").read_bytes()) == finalizer["proof_sha256"],
            "wrong imported SHA proofs")
    source, report = entry_proposal(image, core, streams, finalizer)
    lean_module(out, "ShaEntryProgress", source)
    require(sha((out / "ShaEntryProgress.lean").read_bytes()) == report["proof_sha256"], "changed SHA entry proof")
    write_json(out / "sha-entry-progress.json", report)
    return report


def digest(image, core, out, stream_dir, entries_dir, final_dir, domain_dir):
    from release.acyclic_progress import compile_module

    out, stream_dir, entries_dir, final_dir, domain_dir = (
        p.resolve() for p in (out, stream_dir, entries_dir, final_dir, domain_dir))
    out.mkdir(exist_ok=True, parents=True)
    streams = json.loads((stream_dir / "stream-bounds.json").read_bytes())
    final = json.loads((final_dir / "sha512-final-progress.json").read_bytes())
    domains = (domain_dir / "domains.json").read_bytes()
    require(sha((final_dir / "Sha512FinalProgress.lean").read_bytes()) == final["proof_sha256"] and
            sha((stream_dir / "ShaStreamCost.lean").read_bytes()) == streams["proof_sha256"],
            "wrong SHA-512 dependencies")
    source, report = entry_proposal(image, core, streams, final, domains)
    paths = [out, final_dir, entries_dir, stream_dir, final_dir / "control"]
    checked = compile_module(out, "Sha512DigestProgress", source, paths)
    require(checked == report["proof_sha256"] and sha(domains) == report["callee_domains_sha256"],
            "changed SHA-512 digest proof")
    write_json(out / "sha512-digest-progress.json", report)
    return report


def copy_module(src, out):
    dest = out / src.name
    if dest.exists():
        require(dest.read_bytes() == src.read_bytes(), f"inconsistent SHA proof module {src.name}")
    else:
        shutil.copyfile(src, dest)


def replay_entries(image, core, out, stream_dir, final_dir):
    out.mkdir(parents=True, exist_ok=True)
    for folder in (stream_dir, final_dir):
        for path in folder.iterdir():
            if path.suffix in (".lean", ".olean"):
                copy_module(path, out)
    streams = json.loads((stream_dir / "stream-bounds.json").read_bytes())
    finalizer = json.loads((final_dir / "finalize-progress.json").read_bytes())
    return entries(image, core, out, streams, finalizer)


def fixtures(image, core, out, digest_dir, loans_dir):
    """Bind the fixture graph to independently checked callee and loan modules."""
    from release.acyclic_progress import compile_module, get_report

    out, digest_dir, loans_dir = (Path(p).resolve() for p in (out, digest_dir, loans_dir))
    out.mkdir(parents=True, exist_ok=True)
    fingerprint = sha(image.data)
    digests = get_report(digest_dir, "sha-entry-progress.json", fingerprint)
    domains = get_report(loans_dir, "domains.json", fingerprint)
    require(sha((digest_dir / "ShaEntryProgress.lean").read_bytes()) == digests["proof_sha256"]
            and all(sha((loans_dir / k).read_bytes()) == v for k, v in domains["verification_sources"].items()),
            "SHA proof source changed")
    functions = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): entry
                 for i, entry in image.core_entries(core).items()}
    units, body = [], bytearray()
    for name in ("sha2::sha224_known_answer", "sha2::digest224",
                 "sha256::schema_digest_block_boundaries", "sha256::schema_hash"):
        pc, raw = functions[name]
        units.append(dict(name=name, pc=pc, size=len(raw)))
        body.extend(raw)
    records, transfers, _, _, props = domain_inputs(image, core)
    clauses = [[r[0], props[i]] for i, r in enumerate(records)]
    imports, probes = linkage(image)
    stops = [pc for pc, name in imports.items() if name in ("___stack_chk_fail", "_exit")]
    data = dict(image_sha256=fingerprint, units=units, entries=digests["entries"], loans=clauses,
                transfers=[[pc, target, name] for pc, (target, name) in transfers.items()],
                imports=sorted(imports), probes=sorted(probes), stops=sorted(stops), starts=sorted(image.starts))
    source, report = proposal("fixtures", data, body, (HERE / "sha_ranks/Fixtures.lean.inc").read_bytes(),
                              "Fixture.lean.inc", "Fixtures.json.in", "Fixture.json.in")
    checked = compile_module(out, "ShaFixtureProgress", source, [out, digest_dir, loans_dir])
    require(checked == report["proof_sha256"], "changed fixture proof")
    write_json(out / "sha-fixture-progress.json", report)
    return report


def closed(image, core, out, stream_dir, entries_dir, final_dir, digest_dir, domain_dir, fixtures_dir, small_dir=None):
    """Observe all closed SHA fixtures and replay their whole-entry proofs."""
    from concurrent.futures import ThreadPoolExecutor
    from macho import annotate, literal, words
    from release.acyclic_progress import compile_module, get_report, linked_environment, successor_graph
    from sha_test_entries import Test

    out, stream_dir, entries_dir, final_dir, digest_dir, domain_dir, fixtures_dir = (
        p.resolve() for p in (out, stream_dir, entries_dir, final_dir, digest_dir, domain_dir, fixtures_dir))
    out.mkdir(exist_ok=True, parents=True)
    fingerprint = sha(image.data)
    streams = get_report(stream_dir, "stream-bounds.json", fingerprint)
    small = get_report(small_dir or entries_dir, "finalize-progress.json", fingerprint)
    big = get_report(final_dir, "sha512-final-progress.json", fingerprint)
    wide = get_report(digest_dir, "sha512-digest-progress.json", fingerprint)
    domains = get_report(domain_dir, "domains.json", fingerprint)
    expected = [(stream_dir / "ShaStreamCost.lean", streams["proof_sha256"]),
                (entries_dir / "FinalizeProgress.lean", small["proof_sha256"]),
                (final_dir / "Sha512FinalProgress.lean", big["proof_sha256"]),
                (digest_dir / "Sha512DigestProgress.lean", wide["proof_sha256"]),
                *((domain_dir / name, checksum) for name, checksum in domains["verification_sources"].items())]
    require(all(sha(path.read_bytes()) == h for path, h in expected), "stale imported SHA source")
    paths = [out, digest_dir, final_dir, entries_dir, stream_dir, domain_dir, fixtures_dir, final_dir / "control"]
    header = "import Sha512DigestProgress\nimport ShaLoans\nimport FinalizerDomains\nimport ShaTests\nimport Lean\n"
    compile_module(out, "ShaClosedModel", header + (HERE / "sha_closed_progress.lean.inc").read_text(), paths)
    tests = (fixtures_dir / "ShaTests.lean").read_bytes()
    records, _, names, _, props = domain_inputs(image, core)
    loans = [[r[0], r[3], r[4], props[i]] for i, r in enumerate(records)]
    ids = {names[pc]: (pc, fid) for fid, (pc, _) in image.core_entries(core).items()}
    targets = compressors(image, core)
    imports, probes = linkage(image)
    env = linked_environment(image)
    constants = "def env : Env := ⟨" + ",".join(literal(env[k]) for k in ("starts", "imports", "stops", "probes")) + "⟩"

    def observe(name):
        base, fid = ids[name]
        raw = image._function_bytes(base)
        code = words(raw)
        depths, _ = annotate(base, code, set(image.starts), imports, probes)
        graph = successor_graph(image, base, raw)
        frame, owned, comp, calls = "", [], [], []
        body = bytearray(raw)
        for i, (kind, destinations) in enumerate(graph):
            if kind == "call":
                dst = destinations[0]
                child = image._function_bytes(dst)
                calls.append(dict(name=names[dst], pc=dst, size=len(child), bits=targets.get(dst, (None, 0))[1]))
                body.extend(child)
                if dst in targets:
                    comp.append((i, dst))
        if comp:
            text, owned, _ = caller_loans(base, raw, name, depths, comp, constants, targets)
            frame = text.removeprefix("import ShaLoans\n")
        test = Test(image, imports, names)
        test.run(base, raw)
        fn = {k: core["fns"][fid][k] for k in ("test", "params", "ret", "effects", "requires")}
        data = dict(name=name, pc=base, fid=fid, fn=fn, depths=depths, writes=test.writes, unit=test.reg[0] == 0,
                    graph=graph, calls=calls, frame=frame, constants=constants, owned=owned, loans=loans,
                    small=small, big=big, digest=wide["entries"]["sha512::digest"],
                    sites=[r for r in streams["sites"] if r["caller"] == name])
        source, report = proposal("closed", data, body, (HERE / "sha_ranks/Closed.lean.inc").read_bytes(),
                                  "ClosedPhase.lean.inc", "Closed.json.in", "ClosedCompressor.lean.inc",
                                  "ClosedChild.lean.inc", "ClosedFinal.lean.inc", extra=(tests,))
        module = f"ClosedFixture{base}"
        checked = compile_module(out, module, source, paths)
        require(report["module"] == module and checked == report["proof_sha256"], "changed closed fixture proof")
        return name, report

    owners = ("sha2::incremental_across_blocks", "sha2::known_answers_and_padding",
              "sha512::split_message_and_bad_width", "sha512::widths_and_padding")
    with ThreadPoolExecutor(max_workers=4) as pool:
        result = dict(pool.map(observe, owners))
    require(sum(len(r["phases"]) for r in result.values()) == 8, "missing SHA fixture loops")
    report = dict(image_sha256=fingerprint, entries=result,
                  domain="closed Unit fixtures, normal typed ABI and private valid stack; includes terminal guard failure")
    write_json(out / "sha-closed-progress.json", report)
    return report


def padding_calls(image, imports, entry, compressor, width):
    """Observe each bzero before the independent machine clobbers the argument registers."""
    from sha_bytes import OtherLength, Ptr, bits, scalar
    from sha_final import Final, bytes_le, symbolic

    class Padding(Final):
        def cut(self, address, code, pc):
            self.pc = address + 4*pc

        def call(self, target):
            if self.imports.get(target) == "_bzero":
                dest = self.reg[0]
                require(isinstance(dest, Ptr) and dest.region == "stack", "finalizer zeroing outside stack")
                calls.append((self.pc, -self.sp, dest.offset - self.sp, scalar(self.reg[1])))
            super().call(target)

    rows = []
    wide = width == 128
    for tag, size in enumerate((48, 64, 28, 32) if wide else (32,)):
        for valid in ((False, True) if wide else (True,)):
            for residue in range(width if valid else 1):
                calls = []
                s = Padding(image, imports)
                s.width, s.compressor = width, compressor
                # A mismatched width may not inspect even the low counter bits.
                # Its output region is empty, so every access would fail.
                counter = symbolic("count", 8)
                if valid:
                    lo = (width-1).bit_length()
                    counter = bytes_le(bits(residue, lo)+tuple(("countHigh", i) for i in range(lo, 64)), 8)
                ctx = symbolic("stateBlock", width+width//2) + counter
                if wide:
                    ctx = bytes_le(tag, 4)+symbolic("pad", 4)+ctx+symbolic("high", 8)
                s.reg[0] = s.region("ctx", ctx)
                dest = s.region("out", symbolic("out", size) if valid else [], mutable=True)
                if wide:
                    length = size if valid else OtherLength(size)
                    s.reg[1] = s.region("desc", bytes_le(dest, 8)+bytes_le(length, 8))
                else:
                    s.reg[8] = dest
                s.run(*entry)
                rows.append((tag, valid, residue, calls))
    return rows


def finalizer_observations(image, core):
    """Exercise the independent register and memory model on each input class."""
    from macho import signed, words
    from release.acyclic_progress import linked_environment, routines_by_name
    from sha_final import Final, case

    source_domains(core)
    functions = routines_by_name(image, core)
    base, code = functions["sha512::finalize"]
    target, callee = functions["sha512::compress"]
    require(len(code) == 176*4, "changed SHA-512 finalizer extent")
    raw = words(code)
    # The image reader needs an address. Makoto and Lean independently
    # recompute it from the linked ADRP and ADD words and check the bytes.
    imm = ((raw[15] >> 5) & 0x7ffff)*4 + ((raw[15] >> 29) & 3)
    table = ((base+60)//4096 + signed(imm, 21))*4096 + ((raw[16] >> 10) & 4095)
    widths = image.read(table, 24)
    imports, _ = linkage(image)

    class Trace(Final):
        def cut(self, addr, body, pc):
            path.append(pc)
            return super().cut(addr, body, pc)

    traces = []
    for tag in range(4):
        for valid in (False, True):
            for residue in range(128 if valid else 1):
                path = []
                _, actual, expected = case(image, imports, base, code, target, 128, tag, residue, valid, machine=Trace)
                require(actual == expected, "SHA-512 finalizer memory or output mismatch")
                traces.append((path, len(actual[0]) if valid else 0))
    metadata = dict(**linked_environment(image), pc=base, callee=target, table=table, image_sha256=sha(image.data),
                    symbols=sorted(imports.items()), traces=traces)
    return metadata, code, callee, widths


def proof_dependencies(previous, compressor_dir):
    previous, compressor_dir = (Path(p).resolve() for p in (previous, compressor_dir))
    control = previous / "control"
    old = json.loads((previous / "sha512-final-progress.json").read_bytes())
    rounds = json.loads((compressor_dir / "fixed-rounds.json").read_bytes())
    require(old["image_sha256"] == rounds["image_sha256"], "different archived SHA images")

    def module(directory, name):
        source = (directory / (name + ".lean")).read_bytes()
        obj = (directory / (name + ".olean")).read_bytes()
        return {"source_sha256": sha(source), "olean_sha256": sha(obj)}

    modules = {
        "Sha512FinalProgress": module(previous, "Sha512FinalProgress"),
        "ControlBounds": module(control, "ControlBounds"),
        "Flow": module(control, "Flow"),
        "CompressorSha512": module(compressor_dir, "CompressorSha512"),
        "FixedRounds": module(compressor_dir, "FixedRounds"),
    }
    require(modules["Sha512FinalProgress"]["source_sha256"] == old["proof_sha256"]
            and modules["CompressorSha512"]["source_sha256"] == rounds["entries"]["sha512::compress"]["proof_sha256"]
            and modules["FixedRounds"]["source_sha256"] == rounds["model_sha256"],
            "archived SHA dependencies do not match their proof receipts")
    return {
        "previous_directory": str(previous), "control_directory": str(control),
        "compressor_directory": str(compressor_dir), "image_sha256": old["image_sha256"],
        "compressor_machine_sha256": rounds["entries"]["sha512::compress"]["machine_sha256"],
        "modules": modules,
    }


def wide(image, core, out, compressor_dir=None, previous=None):
    """Generate the SHA-512 finalizer proof, or transport an archived proof."""
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if compressor_dir is None:
        require(previous is None, "missing archived compressor")
        compressor_dir = out / "compressor"
        rounds(image, core, compressor_dir, modules=("sha512",))
    compressor_dir = compressor_dir.resolve()
    data, code, callee, widths = finalizer_observations(image, core)
    if previous is None:
        cost = json.loads((compressor_dir / "fixed-rounds.json").read_bytes())
        c = cost["entries"]["sha512::compress"]
        require(cost["image_sha256"] == data["image_sha256"] and c["pc"] == data["callee"]
                and c["machine_sha256"] == sha(callee) and c["instructions_including_ret"] == 4801
                and c["proof_sha256"] == sha((compressor_dir / "CompressorSha512.lean").read_bytes()),
                "wrong compressor progress proof")
        mode, template, module = "wide", "Wide", "Sha512FinalProgress"
        control = out / "control"
        control.mkdir(exist_ok=True)
        paths = [out, control, compressor_dir]
    else:
        previous = previous.resolve()
        dependencies = proof_dependencies(previous, compressor_dir)
        old = json.loads((previous / "sha512-final-progress.json").read_bytes())
        mode, template, module = "rebind", "Rebound", "Sha512FinalRebound"
        paths = [out, previous, previous / "control", compressor_dir]
    model = (HERE / "sha_ranks" / (template + ".lean.inc")).read_bytes()
    inputs = (callee, widths, (HERE / "sha512_final_progress.lean.inc").read_bytes(),
              (HERE / "sha512_final_progress_cert.lean.inc").read_bytes())
    source, report = proposal(mode, data, code, model, "Trail.lean.inc", template + ".json.in", extra=inputs)

    def check(folder, name, text):
        ordered = [folder] + [p for p in paths if p != folder]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, ordered)))
        src = folder / (name + ".lean")
        src.write_text(text)
        flags = ["-j4", "-DElab.async=true"] if previous is None else []
        cmd = ["lean", *flags, "-DwarningAsError=true", "-R", folder, "-o", src.with_suffix(".olean"), src]
        result = subprocess.run(cmd, cwd=PIN, env=env, text=True, capture_output=True)
        if result.returncode:
            raise ValueError(result.stdout + result.stderr)
        subprocess.run(["leanchecker", name], cwd=PIN, env=env, check=True)
        return result.stdout if previous is None else result.stdout + result.stderr

    if previous is None:
        check(control, "Flow", (HERE.parent / "Flow.lean").read_text())
        check(control, "ControlBounds", (HERE / "ControlBounds.lean.inc").read_text())
    require(sha(source.encode()) == report["proof_sha256"], "changed SHA-512 proof proposal")
    (out / "axiom-audit.log").write_text(check(out, module, source))
    require(sha((out / (module + ".lean")).read_bytes()) == report["proof_sha256"], "changed SHA-512 source")
    if previous is not None:
        require(proof_dependencies(previous, compressor_dir) == dependencies, "SHA dependencies changed during replay")
        report.update({k: old[k] for k in ("complete_instruction_bound", "one_block_maximum", "bad_capacity_maximum",
                                           "callee_instructions", "maximum_caller_words", "domain", "widths")})
        report.update(source_progress_proof=old["proof_sha256"], dependencies=dependencies,
                      olean_sha256=sha((out / (module + ".olean")).read_bytes()))
    write_json(out / "sha512-final-progress.json", report)
    return report


def run(image, core, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    rounds(image, core, out)
    loops(image, core, out)
    return compose(image, out)


def compose_replays(image, out, sha256, sha512, byte_loops):
    """Join independent per-algorithm proofs, requiring the same image and shared model."""
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    image_hash = sha(image.data)
    fixed = {}
    common = None

    for name, directory in (("sha2", sha256), ("sha512", sha512)):
        report = json.loads((directory / "fixed-rounds.json").read_bytes())
        require(report["image_sha256"] == image_hash, "compressor checked a different library")
        row, = report["entries"].items()
        require(row[0] == name + "::compress", "wrong standalone compressor")
        fixed[row[0]] = row[1]
        metadata = {key: value for key, value in report.items() if key != "entries"}
        require(common is None or metadata == common, "inconsistent fixed-round model")
        common = metadata
        require(sha((directory / "FixedRounds.lean").read_bytes()) == report["model_sha256"],
                "changed compressor model")
        for module in ("FixedRounds", "Compressor" + name.capitalize()):
            for extension in (".lean", ".olean"):
                copy_module(directory / (module + extension), out)
    counted = json.loads((byte_loops / "loop-progress.json").read_bytes())
    require(counted["image_sha256"] == image_hash, "byte loops checked a different library")
    for module in ("ShaLoopModel", "ShaStreamLoops"):
        for extension in (".lean", ".olean"):
            copy_module(byte_loops / (module + extension), out)
    copy_module(byte_loops / "Flow.olean", out)
    copy_module(byte_loops / "loop-progress.json", out)
    write_json(out / "fixed-rounds.json", {**common, "entries":fixed})
    return compose(image, out)


def compose(image, out):
    """Compose same-image compressor and byte-loop proofs from this directory."""
    out = out.resolve()
    digest = sha(image.data)
    fixed = json.loads((out/"fixed-rounds.json").read_bytes())
    counted = json.loads((out/"loop-progress.json").read_bytes())
    require(fixed["image_sha256"] == counted["image_sha256"] == digest, "mixed SHA component images")
    compressors, loops = fixed["entries"], counted["sites"]
    require(compressors.keys() == {"sha2::compress","sha512::compress"}, "missing SHA compressor")
    for name, row in compressors.items():
        module = "Compressor" + name.split("::")[0].capitalize()
        require(sha((out / (module+".lean")).read_bytes()) == row["proof_sha256"] and
                sha(image._function_bytes(row["pc"])) == row["machine_sha256"], "mismatched SHA compressor proof")
    for name, expected in counted["lean_sha256"].items():
        require(sha((out/name).read_bytes()) == expected, "mismatched byte-loop proof")
    linked = b"".join(image.read(row["compressor_pc"], 4) for row in loops)
    data = dict(entries=compressors, sites=loops, image_sha256=digest)
    model = (HERE / "StreamBounds.lean.inc").read_bytes()
    source, report = proposal("cost", data, linked, model, "Bound.lean.inc", "Cost.json.in", "CostSite.json.in")
    lean_module(out, "StreamBounds", model.decode())
    lean_module(out, "ShaStreamCost", source)
    write_json(out / "stream-bounds.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--mode", choices=("stream", "rounds", "loops", "finalize", "entries", "digest", "fixtures", "closed", "wide", "rebind", "loans", "domains"), default="stream")
    parser.add_argument("--digests", type=Path, help="entry proofs for fixtures, or SHA-512 digest proofs for closed")
    parser.add_argument("--loans", type=Path, help="checked call domains")
    parser.add_argument("--streams", type=Path, help="stream proof directory")
    parser.add_argument("--finalizer", type=Path, help="corresponding finalizer proof directory")
    parser.add_argument("--entries", type=Path, help="SHA entry proof directory for digest")
    parser.add_argument("--fixtures", type=Path, help="verified private write traces for closed fixtures")
    parser.add_argument("--small", type=Path, help="separate SHA-256 finalizer report directory for closed fixtures")
    parser.add_argument("--compressor", type=Path, help="checked compressor proof directory")
    parser.add_argument("--previous", type=Path, help="archived SHA-512 finalizer proof for rebind")
    args = parser.parse_args()
    if args.compressor and args.mode not in ("wide", "rebind"):
        parser.error("--compressor applies only to --mode wide or rebind")
    if args.mode == "rebind" and not args.compressor:
        parser.error("--mode rebind requires --compressor")
    if args.small and args.mode != "closed":
        parser.error("--small applies only to --mode closed")
    required = {
        "rebind": {"previous"},
        "fixtures": {"digests", "loans"},
        "entries": {"streams", "finalizer"},
        "digest": {"streams", "entries", "finalizer", "loans"},
        "closed": {"streams", "entries", "finalizer", "loans", "digests", "fixtures"},
    }.get(args.mode, set())
    for flag in ("digests", "loans", "streams", "finalizer", "entries", "fixtures", "previous"):
        if flag in required and not getattr(args, flag):
            parser.error(f"--mode {args.mode} requires --{flag}")
        if flag not in required and getattr(args, flag):
            parser.error(f"--{flag} does not apply to --mode {args.mode}")
    image = Image(args.image)
    core = json.loads(args.core.read_bytes())
    if args.mode == "rounds":
        for name, row in rounds(image, core, args.out)["entries"].items():
            print(name, row["instructions_including_ret"], "instructions")
    elif args.mode == "loops":
        report = loops(image, core, args.out)
        print(f"Checked {len(report['sites'])} SHA byte loops")
    elif args.mode == "entries":
        report = replay_entries(image, core, args.out, args.streams, args.finalizer)
        print("Whole SHA entries:", len(report["entries"]))
    elif args.mode == "digest":
        print(digest(image, core, args.out, args.streams, args.entries, args.finalizer, args.loans)["entries"])
    elif args.mode in ("wide", "rebind"):
        print(wide(image, core, args.out, args.compressor, args.previous))
    elif args.mode == "domains":
        report = finalizer_domains(image, core, args.out)
        print(f"Checked {len(report['sites'])} SHA finalizer, digest and schema calls")
    elif args.mode == "loans":
        report = stack_loans(image, core, args.out)
        print(f"Checked {len(report['sites'])} SHA compressor calls")
    elif args.mode == "closed":
        report = closed(image, core, args.out, args.streams, args.entries, args.finalizer, args.digests,
                        args.loans, args.fixtures, args.small)
        print(report["entries"].keys())
    elif args.mode == "fixtures":
        print(fixtures(image, core, args.out, args.digests, args.loans)["entries"])
    elif args.mode == "finalize":
        compressor = rounds(image, core, args.out, modules=("sha2",))["entries"]["sha2::compress"]
        print(finalize(image, core, args.out, compressor)["complete_instruction_bound"])
    else:
        report = run(image, core, args.out)
        print(f"Checked {len(report['sites'])} byte phases including the linked compressors")
