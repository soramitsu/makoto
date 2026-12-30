#!/usr/bin/env python3
"""Read the matching Arm Sail and C revisions and rebind the branch programs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import translation_flow, translation_context, translation_registers
    from . import regenerated_tokens as tokens, branch_helpers
else:
    import translation_flow
    import translation_context
    import translation_registers
    import regenerated_tokens as tokens
    import branch_helpers

census = tokens
pin = census
check, digest, canonical = pin.check, branch_helpers.digest, branch_helpers.canonical
MODEL = "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748"
REPORT = "b416c483c5bf68ddc92130f0b8b872c1e3910c4ab6e10fb72a5a740f481e4096"
CENSUS = "6e0e3584f0d4748d868a6f543e2385b25a35f5e55a5c40b07f463fb6862ea137"
LOCALS = "e095e3532cbd2a06a2cb08090c2650648a7c2db17847a5fa87028115d3a32f00"


def normalized(name, body):
    """Only adapt the spelling of formal parameters for the legacy reader."""
    expected = tokens.branch_signatures()[name][1]
    head = body.split("\n", 1)[0]
    if head == expected:
        return body
    match = re.search(r"\b(zcbz3|zgsz3)[0-9]+\b", expected)
    check(match and name in ("AddrTop", "UsingAArch32", "HaveBRBExt", "HaveStatisticalProfiling"),
          "unexpected signature "+name)
    actual, = re.findall(r"\b"+match[1]+r"[0-9]+\b", head)
    check(not re.search(r"\b"+match[0]+r"\b", body), "formal collision")
    result = re.sub(r"\b"+actual+r"\b", match[0], body)
    check(result.startswith(expected+"\n{"), "changed formal type "+name)
    return result


def read_c(data, current):
    spans = census.index(data)
    parts = {name: normalized(name, data[spans["z"+name]].decode()) for name in tokens.branch_signatures()}
    pos = data.index(b" = eq_zBranchType(zBranchtypetaken, zBranchType_RESET)")
    owner, = [key for key, sl in spans.items() if sl.start < pos < sl.stop]
    fetch = data[spans[owner]].decode()
    obs, ids = tokens.c_tokens(parts["Hint_Branch"], fetch)
    uses = [row.strip() for row in data.splitlines() if b"Branchtypetaken" in row]
    expected = [b"// register Branchtypetaken", b"enum zBranchType zBranchtypetaken;",
                f"zgaz3{ids[5]} = eq_zBranchType(zBranchtypetaken, zBranchType_RESET);".encode(),
                b"zBranchtypetaken = zundefined_BranchType(UNIT);"]
    if current:
        expected += [b"zBranchtypetaken = zhint;", b"zBranchtypetaken = zBranchType_UNKNOWN;"]
    check(sorted(uses) == sorted(expected), "unaccounted reader or writer")
    dest = "Branchtypetaken" if current else "BranchTaken"
    check(fetch.count("z"+dest+" = zBranchType_UNKNOWN;") == 1, "wrong reset target")
    parts["reset"] = dest
    return parts, obs, ids, owner


RECORDING = ("zBRBEBranch", "zSPEBranch", "zSPEBranch__1")


def recording(archive, current, old_base, new_base):
    """Bind the disabled-recording summaries to the actual C definitions."""
    reference = tokens.branch_profile(archive.decode(), True)
    check(current.count(b", zBranchType_RESET, zbranch_conditional);") == 2, "changed reset calls")
    if __package__:
        from . import regenerated_binding as binding
    else:
        import regenerated_binding as binding
    result = binding.qualify(archive, current)
    check(set(RECORDING) <= result["definitions"].keys(), "missing recording body")
    locations = binding.verify_source_locations(archive, old_base, new_base)
    return dict(reference=reference, binding=result, locations={str(k):v for k,v in locations.items()})


def profile_reader(mode, value):
    raw = value if isinstance(value, bytes) else tokens.encoded(value)
    return tokens.run_checker("reconciliation/profiled_branches", [mode], [raw])


def parsed_profile(view, c):
    """Observe grammar trees for the definitions and each proposed edit."""
    for row in view["programs"]:
        owner, _, _, _, text = row
        parser = tokens.syntax.Reader(text, c, indexed_targets=True)
        parser.execution = False
        block = parser.block()
        check(parser.peek() == "<end>", "trailing profile input")
        if not c and owner in (2, 4):
            block = json.loads(profile_reader("sample" if owner == 2 else "buffer", block))
        row[-1] = tokens.syntax.flatten(block)
    if c:
        for row in view["layout"]:
            parser = tokens.syntax.Reader(row[-1], True)
            row[-1] = tokens.syntax.flatten(parser.block())
            check(parser.peek() == "<end>", "trailing accessor code")


def profile_pair(archive, current, old_base, new_base, report):
    """Keep the generated C binding checks separate from path projection."""
    if __package__:
        from . import regenerated_binding as binding
    else:
        import regenerated_binding as binding
    prior, recent, reference, target = (
        json.loads(profile_reader(mode, data))
        for mode, data in (("old", old_base), ("new", new_base),
                           ("reference", archive), ("target", current)))
    check(report["archive"] == binding.OLD, "wrong C reference")
    for name, raw in reference["definitions"].items():
        key = "z"+name
        left, right = raw.encode(), target["definitions"][name].encode()
        if key in binding.NAMES:
            binding.correspond(key, left, right)
        else:
            check(name == "ProfilingBufferEnabled" and not binding.SLOT.search(left),
                  "unexpected buffer scratch")
            binding.bindings(left)
            binding.bindings(right)
            body = binding.adjusted_body(key, left, right)
            mapping = tokens.correspond(body, right)
            check(binding.tokens(binding.rename(body, mapping)) == binding.tokens(right),
                  "changed buffer guard")
    for (_, a, _), (_, b, _) in zip(reference["layout"], target["layout"], strict=True):
        left, right = a.encode(), b.encode()
        binding.bindings(left)
        binding.bindings(right)
        mapping = tokens.correspond(left, right)
        check(binding.tokens(binding.rename(left, mapping)) == binding.tokens(right), "different field reader")
    parsed_profile(recent, False)
    parsed_profile(reference, True)
    parsed_profile(target, True)
    pins = [tokens.branch_pins("old")[0], tokens.branch_pins("new")[0], binding.OLD,
            report["current"], *(report["definitions"][key]["current"] for key in RECORDING)]
    return json.loads(profile_reader("combine", [prior, recent, reference, target, pins]))


def project_new(parts):
    procs = {name: tokens.branch_parse(name, parts[name], True) for name in tokens.branch_signatures()}
    decls = [(name, st) for name, (_, steps) in procs.items() for st in steps if st[0] == "declare"]
    sha = digest(canonical(decls))
    check(sha == LOCALS, f"changed local declarations {len(decls)} {sha}")
    return tokens.branch_result(procs, parts["reset"], "rebound")


def read_sources(path, revision):
    raw = tokens.branch_inputs(path, revision)
    parts = tokens.branch_extract(raw, False)
    return parts, tokens.sail_tokens(path, revision), tokens.branch_profile(raw[0], False)


def definitions(reached, archive, current, expected):
    """Keep a second binding to each complete generated body, including all guards."""
    a, b = census.index(archive), census.index(current)
    result = {}
    for key in ("decoder","execution"):
        group = {}
        for tag, name in reached[key].items():
            sym = "z"+name.replace("z", "zz")
            old, new = digest(archive[a[sym]]), digest(current[b[sym]])
            source = reached["sail_sha256"][name]
            check([source,old] == expected[key][str(tag)], "wrong old body "+sym)
            group[str(tag)] = [sym,source,old,new]
        result[key] = group
    return result


def extract(args):
    if __package__:
        from . import vector_sail
    else:
        import vector_sail
    old = args.old/"src" if args.old.name != "src" else args.old
    new = args.new/"src" if args.new.name != "src" else args.new
    original, _, old_parts = pin.arm(old, "old")
    fresh, code, new_parts = pin.arm(new, "new")
    inputs = json.loads(pin.read(args.bundle/"arm64/observations.json", 1 << 20, pin.OBSERVATIONS))
    reached = pin.reached(code, inputs)
    groups = census.groups(code, reached)
    archive = vector_sail.model(args.snapshot)
    current = pin.read(args.model, 512 << 20, MODEL)
    first, a, profile_a = read_sources(old, "old")
    second, b, profile_b = read_sources(new, "new")
    left, c, ids, before = read_c(archive, False)
    right, d, names, after = read_c(current, True)
    check(before == after, "reset moved to another function")
    old_projection = tokens.branch_project(first, False)
    check(old_projection == tokens.branch_project(left, True) and
          not old_projection["hint"] and not old_projection["reset"], "wrong old branch pair")
    sail = tokens.branch_project(second, False)
    generated = project_new(right)
    check(sail == generated and sail["hint"] and sail["reset"], "different current branch pair")
    programs = []
    for mode, bodies in (("sail", second), ("c", right)):
        trees = [tokens.branch_parse(key, bodies[key], mode == "c") for key in ("BranchTo", "BranchNotTaken")]
        programs.append(json.loads(tokens.branch_text(mode, trees)))
    print("Read", [[len(pr) for pr in pair] for pair in programs], "source and C statements.", flush=True)
    report = dict(old=[a,c,ids], fresh=[b,d,names], sail=sail, generated=generated, programs=programs,
                  prior=old_projection, profiles=[profile_a, profile_b], before=original["revision"],
                  after=fresh["revision"], old_sha256=digest(archive), new_sha256=digest(current),
                  reset_owner=before, groups=groups, observation_sha256=pin.OBSERVATIONS)
    report["protocol"] = tokens.callback("inputs",paths=[args.step_inputs])
    report["recorder"] = tokens.callback("extract",(tokens.HERE/"regenerated_run.h").read_bytes(),
                                         archive,current)
    report["bindings"] = definitions(reached, archive, current, inputs["definitions"])
    report["recording"] = recording(archive, current, old_parts["src/v8_base.sail"],
                                    new_parts["src/v8_base.sail"])
    report["profile_paths"], report["profile_guards"] = profile_pair(
        archive, current, old_parts["src/v8_base.sail"], new_parts["src/v8_base.sail"],
        report["recording"]["binding"])
    report["registers"] = translation_registers.project(
        new_parts["src/v8_base.sail"].decode(), current,
        pin.read(new/"impdefs.sail", 1 << 20, dict(fresh["inputs"])["src/impdefs.sail"]).decode(),
        args.library)
    report["callbacks"] = tokens.emulator_projection(args.library, new, current)
    report["context"] = translation_context.project(new_parts["src/v8_base.sail"].decode(), current)
    report["address"] = translation_flow.project(old_parts["src/v8_base.sail"].decode(),
        new_parts["src/v8_base.sail"].decode(), archive, current)
    coverage = census.inventory(archive, current, groups)
    report.update(compared=coverage["groups"], definitions=coverage["definitions"])
    return report, archive, current


def verify_observations(record, coverage):
    targets = record["groups"]
    check({key: len(names) for key,names in targets.items()} ==
          {"tables":6, "decoders":62, "instructions":35, "profiles":11, "helpers":30, "system":3},
          "different selected C functions")
    names = [name for section in targets.values() for name in section]
    check(len(set(names)) == len(names) and record["definitions"].keys() == set(names),
          "duplicate or missing selection")
    all_defs = coverage["definitions"]
    check(len(all_defs) + len(coverage["removed"]) == coverage["old"] and
          len(all_defs) + len(coverage["added"]) == coverage["fresh"], "different model size")
    check(set(all_defs.values()) <= {"renumbered","identical","lexical","other"} and
          Counter(all_defs.values()) == coverage["totals"], "unaccounted comparison result")
    check(record["definitions"] == {key: all_defs[key] for key in names}, "different selected inventory")
    check(record["compared"] == coverage["groups"] ==
          {key: dict(Counter(all_defs[k] for k in group)) for key,group in targets.items()},
          "different inventory totals")
    check(record["new_sha256"] == MODEL and record["before"] == pin.ARM["old"][0] and
          record["after"] == pin.ARM["new"][0] and record["observation_sha256"] == pin.OBSERVATIONS,
          "different Arm inputs")
    for key,group in (("execution", "instructions"), ("decoder", "decoders")):
        check({row[0] for row in record["bindings"][key].values()} == set(targets[group]),
              "incomplete body bindings")
    evidence = record["recording"]["binding"]
    bound = evidence["definitions"]
    check(evidence["archive"] == record["old_sha256"] and evidence["current"] == MODEL and
          record["recording"]["locations"] == {"15":28,"40":25,"39":2}, "different location map")
    check(record["profiles"] == ["0bcef248adc9b1daf7756e856cb67db60ce5f0a137efd4608c65691a41712474"]*2
          and record["recording"]["reference"] ==
          "ce8399dbdc6adb85e4df2b611af7b87b1d47066ed9067a74420af10d7f93b802"
          and set(RECORDING) <= bound.keys() and
          {"zAddWithCarry","zIsZero","zinteger_subrange","zConditionHolds"} <= bound.keys(),
          "unverified recording or arithmetic helper")
    check(record["sail"] == record["generated"] and record["sail"]["hint"] and
          record["sail"]["reset"] and not record["prior"]["hint"] and not record["prior"]["reset"],
          "mismatched profiles")
    tokens.recorder_witness(record["recorder"])
    tokens.protocol(record["protocol"])
    profile_reader("profile", record["profile_paths"]).decode()
    profile_reader("guard", record["profile_guards"]).decode()
    translation_registers.witness(record["registers"], record["context"])
    context = record["context"]
    check(context["sail"] == context["generated"] and len(context["controls"]) == 12 and
          len(context["sail"]["selections"]) == 32 and len(context["sail"]["contexts"]) == 80 and
          set(context["bodies"]) == set(translation_context.NAMES), "different context effects")
    check(record["address"]["current"] == record["address"]["output"] and
          record["address"]["earlier"] == record["address"]["snapshot"] and
          record["address"]["current"] != record["address"]["earlier"], "different wrapper observations")


def replay_sources(bundle, raw, deps):
    """Ask each projection for its generated module. Makoto joins the checked local sources."""
    record = json.loads(raw)
    program = tokens.read(bundle/"arm64/operands/branch-operands.json",1<<20)
    generated = branch_helpers.operand_extension(program, deps)
    generated.update(tokens.protocol(record["protocol"]))
    generated.update(
        RecorderReadback=tokens.recorder_witness(record["recorder"]),
        EmulatorReadback=tokens.emulator_witness(record["callbacks"]),
        AddressInstances=translation_flow.witness(record["address"]),
        ContextTables=translation_context.witness(record["context"]),
        BranchCode=tokens.branch_text("witness", record["programs"]),
        BranchProfileCode=profile_reader("profile", record["profile_paths"]).decode(),
        BranchProfileGateCode=profile_reader("guard", record["profile_guards"]).decode(),
        RegisterTables=translation_registers.witness(record["registers"], record["context"]),
        BranchObservations=tokens.witness(record["old"],record["fresh"],record["sail"],record["generated"]))
    return tokens.ledger("sources", canonical(generated), canonical(dict.fromkeys(deps)))


def checked_proof(bundle, folder):
    raw = tokens.read(folder/"observations.json",2<<20,REPORT)
    _, full, memory, helpers, _ = branch_helpers.replay_inputs(bundle)
    sources = replay_sources(bundle,raw,full|memory|helpers)
    return json.loads(tokens.ledger("archive",raw,sources,paths=[folder]))


def observe_replay(work):
    """Host bridge for the symbolic readers and separate warm and cold Lean workers."""
    options = json.loads((work/"options").read_bytes())
    lean = Path(options["lean-bin"]).resolve(strict=True)
    bundle = Path(options["bundle"])
    raw = tokens.read(Path(options["observations"]),2<<20,REPORT)
    base, full, memory, helpers, pinned = branch_helpers.replay_inputs(bundle)
    deps = full|memory|helpers
    sources = replay_sources(bundle,raw,deps)
    src = json.loads(sources)
    if "trusted-objects" in options:
        cache = Path(options["trusted-objects"])
        path = work/"warm"
        path.mkdir()
        reports = branch_helpers.operand_warm(lean,path,src,[(full,cache),
            (memory,Path(options.get("memory-objects",cache))),
            (helpers,Path(options.get("branch-objects",cache)))],
            extension_order=tuple(tokens.replay_plan()["extra"]))
    else:
        entire = branch_helpers.bodies.replay(deps|src,work/"cold",lean,int(options.get("jobs",1)))
        branch_helpers.bodies.verify({k:entire[k] for k in full},base)
        prior = {k:entire[k] for k in helpers}
        branch_helpers.verify_extension(prior,{k:entire[k] for k in memory})
        check(prior==pinned["reports"],"different branch reports")
        reports = {k:entire[k] for k in src}
    (work/"observations").write_bytes(raw)
    (work/"sources").write_bytes(sources)
    (work/"reports").write_bytes(canonical(reports))


def handler_proofs(bundle):
    _, full, memory, helpers, _ = branch_helpers.replay_inputs(bundle)
    deps = full | memory | helpers
    program = tokens.read(bundle/"arm64/operands/branch-operands.json", 1 << 20)
    extra = branch_helpers.operand_extension(program, deps)
    return deps | extra


def handler_check(mode, *inputs):
    return json.loads(tokens.run_checker("reconciliation/sail_handlers", [mode], inputs))


def read_handlers(proofs, obs, data, model, sail, *, current):
    """Feed the symbolic observers and independent replay sources to the native reader."""
    if __package__:
        from . import body_scratch, memory_single
        from . import memory_sources, execute_bodies
    else:
        import body_scratch, memory_single
        import memory_sources
        import execute_bodies
    bodies = branch_helpers.bodies
    spans = {name.encode(): (sl.start, sl.stop) for name, sl in tokens.index(model).items()}
    with TemporaryDirectory(prefix="dispatch-tables-") as work:
        root = Path(work)
        (root/"armv9.c").write_bytes(model)
        (root/"instrs64.sail").write_bytes(data)
        subprocess.run(["sh", bodies.HERE/"sail_arguments/project.sh", root, str(int(current))], check=True)
        projected = tokens._reader("sail_arguments", "projected", root)
    source, generated, modules = json.loads(projected)
    tables, calls, _ = source
    slots = tokens.dispatch_slots(model, generated, current)
    reserved = pin.read(bodies.HERE/"SailReserved.lean", 1 << 16)
    sites = handler_check("sites", projected, reserved, proofs["HiddenRegisters"].encode())
    del modules["SailReserved"]
    print("Reconstructed six tables and relative offsets.", flush=True)
    result = json.loads(tokens.run_checker(tokens.ARGUMENTS, ["inventory"],
                                           [canonical(source), canonical(sites)]))
    effects = {}
    definitions, routines, programs, requests = bodies.read_programs(
        data.decode("ascii"), model, spans, calls, sites, tables, result)
    print("Re-executed both decoders at all 971 sites.", flush=True)
    bodies.reached_effects(result, routines, requests, effects)
    print("Re-executed", result["unique"], "requests,", result["paths"], "paths.", flush=True)
    mem = {i: routines[i] for i in memory_sources.NAMES}
    rows = {i: obs["execution"][name] for i, name in memory_sources.NAMES.items()}
    terms, _, _ = memory_sources.generate(mem, rows)
    reader = "reconciliation/branch_terms"
    schedule = canonical(obs)
    pairs = canonical({i: routines[i] for i in range(1, 6)})
    jobs = tokens.run_checker(reader, ["observed"], [schedule, pairs])
    states = execute_bodies.branch_states(json.loads(jobs))
    branches, counts = json.loads(tokens.run_checker(reader, ["programs"], [schedule, canonical(states)]))
    print("Checked actual memory and branch expressions.", flush=True)
    scratch = body_scratch.check_model(model, definitions, routines, tables, requests,
                                       spans=spans, controls=True, execution=result["execution"])
    print("Checked scratch lifetimes:", scratch["static_cells"], flush=True)
    displacements, alignment, _ = memory_sources.helper_sources(sail, model, spans)
    offsets = memory_sources.project_helpers("offsets", displacements)
    predicates = int(memory_sources.project_helpers("alignment", alignment))
    parts, _, total = memory_single.generate(memory_single.helpers(sail, model, spans))
    files = dict(dispatch=modules, decode=bodies.render_decoders(programs), execution=effects,
                 memory={"MemoryCallsObserved": terms}, branch={"BranchOperandsObserved": branches},
                 offsets={"MemoryCallsOffsets": offsets}, parts={"MemoryCallsPartRows": parts})
    hashes = handler_check("exports", canonical(proofs), canonical(files))
    print("Checked", predicates, "alignment cases and", total, "memory transfers.", flush=True)
    packet = dict(dispatch=slots, scratch=scratch, predicates=predicates, transfers=total,
                  z3=execute_bodies.z.get_version_string(), observations=result, exports=hashes, branch_paths=counts)
    return handler_check("report", canonical(obs), canonical(packet), reserved, model, data)


def handler_command(args):
    if __package__:
        from . import regenerated_binding
    else:
        import regenerated_binding
    usage = "usage: --handlers --bundle DIR --new DIR --model FILE --out NEW_FILE [--old]"
    if args in (["--help"], ["-h"]):
        print(usage)
        return
    try:
        options = json.loads(tokens.run_checker("reconciliation/sail_handlers", ["options", *args], []))
    except ValueError:
        print(usage, file=sys.stderr)
        raise SystemExit(2)
    bundle, new, model, out = (Path(options[k]) for k in ("bundle", "new", "model", "out"))
    if out.exists() or out.is_symlink():
        print("choose a fresh report path", file=sys.stderr)
        raise SystemExit(2)
    _, data, _ = pin.arm(new, "new")
    obs = json.loads(pin.read(bundle/"arm64/observations.json", 1 << 20, pin.OBSERVATIONS))
    pin.reached(data, obs)
    sail = (new if new.name == "src" else new/"src")/"instrs64.sail"
    current = not options.get("old")
    code = pin.read(model, 512 << 20, MODEL if current else regenerated_binding.OLD)
    raw = canonical(read_handlers(handler_proofs(bundle), obs, data, code, sail, current=current))
    with out.open("xb") as f:
        f.write(raw)
    print(digest(raw))


BUILD = "d380f1f1990f292ebc5477c9a2a55cdcf7c1c8fe6185a1f400cd1b02eefed96f"
HANDLERS = ("8e56dc7970dbac28d5b95f0b08a67bd75ea00b60f1d4ec41148ce3cdc088c267",
            "6f3ab7ca30ba1cc9db7cbe7b197616924def25ee599e9e7d28c67def95c4a67e")
PROBES = ("92a63a656844c9c6e84f5c959fc28a272bf47bf12d850b0e3ec67eefba9e7ab5",
            "b37ea32fffef908a587a21ede59d6c4ff95cee9a53b90d23980e00d58991b7fb")


def archived_handlers(bundle, folder, record):
    obs = json.loads(pin.read(bundle/"arm64/observations.json", 1 << 20, pin.OBSERVATIONS))
    reports, probes = [], []
    for i, label in enumerate(("old", "new")):
        reports.append(json.loads(pin.read(folder/f"handler-{label}.json", 2 << 20, HANDLERS[i])))
        probes.append(json.loads(pin.read(folder/f"probe-{label}.json", 1 << 20, PROBES[i])))
    packet = pin.encoded([obs, record["bindings"], *reports, *probes])
    pin.run_checker("reconciliation/sail_handlers", ["archive"],
                    [packet, pin.read(tokens.HERE/"SailReserved.lean", 1 << 16)])


def archive_proofs(folder, bundle, generation):
    """Replay the independent projection, handler and branch proof inputs."""
    for side in ("old", "new"):
        pin.arm(folder/"inputs"/side/"arm-v9.4-a", side)
    inputs = json.loads(generation.read_bytes())
    arm = folder/"arm64"
    proofs = arm/"replay"
    record = json.loads(pin.read(proofs/"observations.json", 2 << 20, REPORT))
    coverage = json.loads(pin.read(arm/"inventory.json", 16 << 20, CENSUS))
    verify_observations(record,coverage)
    archived_handlers(bundle, arm, record)
    result = checked_proof(bundle, proofs)
    check(result["trusted"] == 827 and (arm/"cold.json").is_file(),
          "expected separately replayed dependency and extension ledgers")
    logs = json.loads(pin.read(arm/"cold.json", 8 << 20))
    base, full, memory, helpers, saved = branch_helpers.replay_inputs(bundle)
    check(logs.keys() == full.keys() | memory.keys() | helpers.keys(), "incomplete dependency ledger")
    branch_helpers.bodies.verify({k:logs[k] for k in full}, base)
    deps = {k:logs[k] for k in helpers}
    branch_helpers.verify_extension(deps, {k:logs[k] for k in memory})
    check(deps == saved["reports"], "different branch dependencies")
    print("Matched",inputs["output_bytes"],"bytes by recorded digest,",result["prior"],
          "dependencies,",result["extension"],"extension modules and",result["conclusions"],
          "conclusions.",flush=True)


def reextract(root, bundle):
    """Repeat the Sail and C readers using only the packet's input files."""
    sources = root/"inputs"
    old, new = (sources/side/"arm-v9.4-a" for side in ("old","new"))
    releases = sources/"releases"
    archive = releases/"sail-0.19.tbz"
    preflight = pin.preflight(old, new, releases/"sail-0.17.1.tbz", archive, bundle)
    prior = pin.read(bundle/"arm64/preflight/sail-preflight.json", 2 << 20,
                     "953c376f131162e16864d56aae0316243eacc91b681ce9af9d9d9bcee56ba8de")
    check(preflight == prior, "different preflight")
    tool = root/"toolchain"
    observed = root/"arm64/replay"
    with TemporaryDirectory(prefix="makoto-sail-library-") as tmp:
        library = Path(tmp)/"lib"
        staged = pin.stage_library(archive, library)
        check(staged == json.loads(pin.read(tool/"inputs.json",1 << 20,BUILD))["release"],
              "different release library")
        args = argparse.Namespace(bundle=bundle, old=old, new=new, library=library, step_inputs=observed,
            model=tool/"arm-v9.4-a/armv9.c", snapshot=new/"snapshots/c/armv9.c.gz")
        report, first, second = extract(args)
    check(canonical(report) == pin.read(observed/"observations.json",2 << 20,REPORT),
          "changed paired projections")
    complete = census.inventory(first, second, report["groups"], complete=True)
    verify_observations(report, complete)
    check(digest(canonical(complete)) == CENSUS, "changed C definition inventory")
    proofs = handler_proofs(bundle)
    original = json.loads(pin.read(bundle/"arm64/observations.json", 1 << 20,pin.OBSERVATIONS))
    _, code, _ = pin.arm(new,"new")
    for i,model in enumerate((first,second)):
        live = read_handlers(proofs, original, code, model, new/"src/instrs64.sail", current=i == 1)
        check(digest(canonical(live)) == HANDLERS[i], "changed handler extraction")
    print("Reconstructed the Sail and C projections, inventory and both handler reports.", flush=True)


def main():
    if len(sys.argv) == 5 and sys.argv[1] == "--archive-proofs":
        return archive_proofs(*(Path(arg) for arg in sys.argv[2:]))
    if len(sys.argv) == 4 and sys.argv[1] == "--reextract":
        return reextract(Path(sys.argv[2]), Path(sys.argv[3]))
    if sys.argv[1:2] == ["--handlers"]:
        return handler_command(sys.argv[2:])
    if len(sys.argv) == 3 and sys.argv[1] == "--observe-replay":
        return observe_replay(Path(sys.argv[2]))
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("old", "new", "snapshot", "model", "library", "bundle", "step-inputs", "out"):
        p.add_argument("--"+name, required=True, type=Path)
    p.add_argument("--complete", action="store_true", help="compare every indexed C definition")
    args = p.parse_args()
    if args.out.exists():
        p.error("choose a fresh output folder")
    obs, archive, current = extract(args)
    raw = canonical(obs)
    check(digest(raw) == REPORT, "changed projection")
    args.out.mkdir()
    (args.out/"observations.json").write_bytes(raw)
    print(digest(raw), obs["compared"], flush=True)
    if args.complete:
        result = census.inventory(archive, current, obs["groups"], complete=True)
        verify_observations(obs, result)
        raw = canonical(result)
        check(digest(raw) == CENSUS, "changed inventory")
        (args.out/"inventory.json").write_bytes(raw)
        print(digest(raw), result["totals"])


if __name__ == "__main__":
    main()
