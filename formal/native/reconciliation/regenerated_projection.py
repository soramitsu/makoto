#!/usr/bin/env python3
"""Read the matching Arm Sail and C revisions and rebind the branch programs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

if __package__:
    from . import regenerated_census as census, regenerated_program as program, translation_flow, emulator_callbacks, translation_context, regenerated_recorder, regenerated_stream, branch_profile
    from . import branch_guards, translation_registers
    from . import regenerated_tokens as tokens, branch_operands as operands
else:
    import regenerated_census as census
    import regenerated_program as program
    import translation_flow
    import emulator_callbacks
    import translation_context
    import regenerated_recorder
    import regenerated_stream
    import branch_profile
    import branch_guards
    import translation_registers
    import regenerated_tokens as tokens
    import branch_operands as operands

pin = census.pin
bp = census.branch_project
check, digest, canonical = pin.check, operands.digest, operands.canonical
MODEL = "ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748"
REPORT = "b416c483c5bf68ddc92130f0b8b872c1e3910c4ab6e10fb72a5a740f481e4096"
CENSUS = "6e0e3584f0d4748d868a6f543e2385b25a35f5e55a5c40b07f463fb6862ea137"
LOCALS = "e095e3532cbd2a06a2cb08090c2650648a7c2db17847a5fa87028115d3a32f00"


def normalized(name, body):
    """Only adapt the spelling of formal parameters for the legacy reader."""
    expected = bp.SIGNATURES[name][1]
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
    parts = {name: normalized(name, data[spans["z"+name]].decode()) for name in bp.SIGNATURES}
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
    reference = bp.profile(archive.decode(), True)
    check(current.count(b", zBranchType_RESET, zbranch_conditional);") == 2, "changed reset calls")
    if __package__:
        from . import regenerated_binding as binding
    else:
        import regenerated_binding as binding
    result = binding.qualify(archive, current)
    check(set(RECORDING) <= result["definitions"].keys(), "missing recording body")
    locations = binding.verify_source_locations(archive, old_base, new_base)
    return dict(reference=reference, binding=result, locations={str(k):v for k,v in locations.items()})


def project_new(parts):
    procs = {name: bp.parse(name, parts[name], True) for name in bp.SIGNATURES}
    decls = [(name, st) for name, (_, steps) in procs.items() for st in steps if st[0] == "declare"]
    sha = digest(canonical(decls))
    check(sha == LOCALS, f"changed local declarations {len(decls)} {sha}")
    return bp.project_parsed(procs, parts["reset"], True)


def read_sources(path, revision):
    raw = bp.inputs(path, revision)
    parts = bp.extract(raw, False)
    return parts, tokens.sail_tokens(path, revision), bp.profile(raw[0], False)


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
        from . import hidden_dispatch
    else:
        import hidden_dispatch
    old = args.old/"src" if args.old.name != "src" else args.old
    new = args.new/"src" if args.new.name != "src" else args.new
    original, _, old_parts = pin.arm(old, "old")
    fresh, code, new_parts = pin.arm(new, "new")
    inputs = json.loads(pin.read(args.bundle/"arm64/observations.json", 1 << 20, pin.OBSERVATIONS))
    _, _, reached = pin.reached(code, inputs)
    groups = census.groups(code, reached)
    archive = hidden_dispatch.model(args.snapshot)
    current = pin.read(args.model, 512 << 20, MODEL)
    first, a, profile_a = read_sources(old, "old")
    second, b, profile_b = read_sources(new, "new")
    left, c, ids, before = read_c(archive, False)
    right, d, names, after = read_c(current, True)
    check(before == after, "reset moved to another function")
    old_projection = bp.project(first, False)
    check(old_projection == bp.project(left, True) and
          not old_projection["hint"] and not old_projection["reset"], "wrong old branch pair")
    sail = bp.project(second, False)
    generated = project_new(right)
    check(sail == generated and sail["hint"] and sail["reset"], "different current branch pair")
    programs = [program.statements(second, False), program.statements(right, True)]
    print("Read", [[len(pr) for pr in pair] for pair in programs], "source and C statements.", flush=True)
    report = dict(old=[a,c,ids], fresh=[b,d,names], sail=sail, generated=generated, programs=programs,
                  prior=old_projection, profiles=[profile_a, profile_b], before=original["revision"],
                  after=fresh["revision"], old_sha256=digest(archive), new_sha256=digest(current),
                  reset_owner=before, groups=groups, observation_sha256=pin.OBSERVATIONS)
    report["protocol"] = regenerated_stream.inputs(args.step_inputs)
    report["recorder"] = regenerated_recorder.extract(archive, current)
    report["bindings"] = definitions(reached, archive, current, inputs["definitions"])
    report["recording"] = recording(archive, current, old_parts["src/v8_base.sail"],
                                    new_parts["src/v8_base.sail"])
    report["profile_paths"] = branch_profile.qualify(
        archive, current, old_parts["src/v8_base.sail"], new_parts["src/v8_base.sail"],
        report["recording"]["binding"])
    report["profile_guards"] = branch_guards.qualify(
        archive, current, old_parts["src/v8_base.sail"], new_parts["src/v8_base.sail"])
    report["registers"] = translation_registers.project(
        new_parts["src/v8_base.sail"].decode(), current,
        pin.read(new/"impdefs.sail", 1 << 20, dict(fresh["inputs"])["src/impdefs.sail"]).decode(),
        args.library)
    report["callbacks"] = emulator_callbacks.project(args.library, new, current)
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
    regenerated_recorder.witness(record["recorder"])
    regenerated_stream.checked(record["protocol"])
    branch_profile.witness(record["profile_paths"])
    branch_guards.witness(record["profile_guards"])
    translation_registers.witness(record["registers"], record["context"])
    context = record["context"]
    check(context["sail"] == context["generated"] and len(context["controls"]) == 12 and
          len(context["sail"]["selections"]) == 32 and len(context["sail"]["contexts"]) == 80 and
          set(context["bodies"]) == set(translation_context.NAMES), "different context effects")
    check(record["address"]["current"] == record["address"]["output"] and
          record["address"]["earlier"] == record["address"]["snapshot"] and
          record["address"]["current"] != record["address"]["earlier"], "different wrapper observations")


def main():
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
