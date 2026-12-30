#!/usr/bin/env python3
"""Re-extract dispatch, decode, execution, memory and branch arguments.

The input is complete C from the authenticated build, without replacing
any declaration, label, assignment, effect or temporary name. The comparison
target for each exported program is the corresponding Lean input in the
independently replayed retail closure.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import re

if __package__:
    from . import regenerated_projection as projection, regenerated_tokens, regenerated_binding as rb
    from . import execute_bodies, decode_bodies as bodies
    from . import body_scratch, memory_single, memory_alignment, memory_offset
    from . import memory_sources, branch_operands_source as branch
else:
    import regenerated_projection as projection
    import regenerated_tokens
    import regenerated_binding as rb
    import execute_bodies
    import decode_bodies as bodies
    import body_scratch, memory_single, memory_alignment, memory_offset
    import memory_sources
    import branch_operands_source as branch

check, digest, canonical = projection.check, projection.digest, projection.canonical
operands, pin = projection.operands, projection.pin


def read_proofs(bundle):
    _, full, memory, helpers, _ = operands.branch_helpers.replay_inputs(bundle)
    deps = full | memory | helpers
    extra = operands.extension(pin.read(bundle/"arm64/operands/branch-operands.json",
                                        1 << 20, operands.EXTENSION), deps)
    return deps | extra


def same_files(proofs, files):
    for name, source in files.items():
        check(name in proofs and source == proofs[name], "changed semantic input "+name)
    return digest(canonical(files))


def dispatch_slots(model, spans, tables, current):
    """Pair each SEE guard with its own two global integers.

    The native guard reader matched the ordered copy and tag comparison.
    Check uniform types and isolation across clauses and the whole model,
    including the initialization and reverse-order destruction calls.
    """
    expected, hooks, rows = Counter(), set(), {}
    for group, count in regenerated_tokens.group_sizes().items():
        name = ("z__DecodeA64_"+group).encode()
        start, end = spans[name]
        body = model[start:end]
        cells = set()
        rows[group] = []
        clauses = regenerated_tokens.decoder_cases(body, group, current)
        for (clause, *_), (tag, *_) in zip(clauses, tables[group], strict=True):
            refs = rb.SLOT.findall(clause.encode())
            check(len(refs) == 5, "unexpected dispatch scratch use")
            first, limit = refs[0], refs[2]
            check(refs == [first,first,limit,limit,limit] and len({first,limit}-cells) == 2,
                  "aliased dispatch scratch")
            cells.update((first,limit))
            rows[group].append([tag,first.decode(),limit.decode()])
        check(len(cells) == 2*count and Counter(rb.SLOT.findall(body)) ==
              Counter({v.encode():n for _,a,b in rows[group] for v,n in ((a,2),(b,3))}),
              "unaccounted dispatch scratch")
        check(cells.isdisjoint(expected), "shared dispatch scratch")
        region = rb.region(model, slice(start,end), name, cells)
        used = Counter(rb.SLOT.findall(region))
        check(all(used[a.encode()] == 5 and used[b.encode()] == 6 for _,a,b in rows[group]) and
              used.keys() == cells, "unexpected dispatch scratch lifetime")
        expected.update(used)
        hooks.add(name)
        expected[b"startup_"+name] = expected[b"finish_"+name] = 2
    rb.hooks(model,hooks)
    refs = re.finditer(rb"zghz3\d+|(?:startup|finish)_z\w+",model)
    check(Counter(m[0] for m in refs if m[0] in expected) == expected, "nonlocal dispatch scratch")
    return rows


def observe(proofs, obs, data, model, sail):
    return read_handlers(proofs, obs, data, model, sail, current=digest(model) == projection.MODEL)


def read_handlers(proofs, obs, data, model, sail, *, current):
    """Read an authenticated input using the selected C backend dialect."""
    text = data.decode("ascii")
    spans = {name.encode(): (sl.start, sl.stop) for name, sl in regenerated_tokens.index(model).items()}
    with TemporaryDirectory(prefix="dispatch-tables-") as work:
        root = Path(work)
        (root/"armv9.c").write_bytes(model)
        (root/"instrs64.sail").write_bytes(data)
        subprocess.run(["sh", bodies.HERE/"sail_arguments/project.sh", root, str(int(current))], check=True)
        source, generated, exports = json.loads(regenerated_tokens._reader("sail_arguments", "projected", root))
    tables, calls, _ = source
    slots = dispatch_slots(model, spans, generated, current)
    reserved = exports.pop("SailReserved")
    check(reserved.encode() == pin.read(bodies.HERE/"SailReserved.lean", 1 << 16),
          "different reserved source")
    normalized = [[tag, mask, value, [[lo, 64-shift] for shift,lo in fields]]
                  for tag,mask,value,fields in generated["Reserved"]]
    check(normalized == tables["Reserved"] and all(
          0 <= lo and 1 <= width <= 32 and lo+width <= 32
          for _,_,_,fields in normalized for lo,width in fields), "changed reserved clause")
    hashes = {"dispatch": same_files(proofs, exports)}
    print("Reconstructed six tables and relative offsets.", flush=True)
    sites = [(int(a, 16), int(b, 16)) for a, b in re.findall(
        r"\((0x\w+), (0x\w+)\)", proofs["HiddenRegisters"].split("def sites :", 1)[1])]
    result = json.loads(regenerated_tokens.run_checker(regenerated_tokens.ARGUMENTS, ["inventory"],
                                                       [canonical(source), canonical(sites)]))
    definitions = {tag: bodies.extract(text, model, spans, name)
                   for name, (_, tag) in calls.items() if str(tag) in result["first_tags"]}
    programs, requests = bodies.compare_decoders(sites, tables, definitions)
    check(len(programs) == 62 and len(requests) == 971 and
          canonical(requests) == canonical(obs["requests"]), "changed instruction requests")
    hashes["decode"] = same_files(proofs, bodies.render_decoders(programs))
    print("Re-executed both decoders at all 971 sites.", flush=True)
    routines = {i: bodies.extract(text, model, spans, execute_bodies.symbol(k))
                for k,i in bodies.TARGETS.items()}
    effects = {}
    result["guards"] = [sum(len(v[j]) for v in programs.values()) for j in (1, 2)]
    result["definitions"] = {
        group: {str(i): [digest(s.encode()) for s in pair] for i, pair in source.items()}
        for group, source in (("decoder", definitions), ("execution", routines))}
    result["requests"] = requests
    bodies.reached_effects(result, routines, requests, effects)
    for key in obs:
        if key != "definitions":
            check(canonical(result[key]) == canonical(obs[key]), "unexpected "+key)
    check(result.keys() == obs.keys(), "different observation fields")
    hashes["execution"] = same_files(proofs, effects)
    print("Re-executed", result["unique"], "requests,", result["paths"], "paths.", flush=True)
    mem = {i: routines[i] for i in memory_sources.NAMES}
    rows = {i: obs["execution"][name] for i, name in memory_sources.NAMES.items()}
    terms, _, _ = memory_sources.generate(mem, rows)
    hashes["memory"] = same_files(proofs, {"MemoryCallsObserved": terms})
    pairs = {i: routines[i] for i in branch.NAMES}
    terms, counts = branch.observed(pairs, obs)
    hashes["branch"] = same_files(proofs, {"BranchOperandsObserved": terms})
    print("Checked actual memory and branch expressions.", flush=True)
    scratch = body_scratch.check_model(model, definitions, routines, tables, requests,
                                       spans=spans, controls=True, execution=result["execution"])
    print("Checked scratch lifetimes:", scratch["static_cells"], flush=True)
    offsets = memory_offset.generate(memory_offset.helpers(sail, model, spans))
    hashes["offsets"] = same_files(proofs, {"MemoryCallsOffsets": offsets})
    predicates = memory_alignment.compare(memory_alignment.helpers(sail, model, spans))
    parts, _, total = memory_single.generate(memory_single.helpers(sail, model, spans))
    hashes["parts"] = same_files(proofs, {"MemoryCallsPartRows": parts})
    print("Checked", predicates, "alignment cases and", total, "memory transfers.", flush=True)
    return dict(model=digest(model), dispatch=slots, scratch=scratch, predicates=predicates, transfers=total, sail=digest(data), z3=branch.z.get_version_string(),
                clauses=sum(map(len,generated.values())), observations=result, exports=hashes,
                branch_paths=counts, reserved_sha256=digest(reserved.encode()))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("bundle", "new", "model", "out"):
        p.add_argument("--"+name, required=True, type=Path)
    p.add_argument("--old", action="store_true",
                   help="read the decompressed snapshot against the same current Sail decoders")
    args = p.parse_args()
    if args.out.exists():
        p.error("choose a fresh report path")
    _, data, _ = pin.arm(args.new, "new")
    obs = json.loads(pin.read(args.bundle/"arm64/observations.json", 1 << 20, pin.OBSERVATIONS))
    pin.reached(data, obs)
    sail = (args.new if args.new.name == "src" else args.new/"src")/"instrs64.sail"
    expected = rb.OLD if args.old else projection.MODEL
    report = observe(read_proofs(args.bundle), obs, data, pin.read(args.model, 512 << 20, expected), sail)
    with args.out.open("xb") as f:
        f.write(canonical(report))
    print(digest(canonical(report)))


if __name__ == "__main__":
    main()
