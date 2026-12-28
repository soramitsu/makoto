"""Prove bounded completion and store ranges of linked scalar codec paths under their source contracts."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker, verify_frame
from core_expr import boolean
from release.acyclic_progress import compile_module
from core_verify import contract_domain, equivalence, inputs, linked_callees
from flow import signed, words
from macho import Image, require
from norito import sha, write_json
from release.checksum_domains import lean

NAMES = {
    "encoder::write_word", "encoder::write_signed", "encoder::write_nonzero",
    "payload::write_word", "payload::write_signed", "payload::write_nonzero",
    "payload::read_word", "payload::read_signed", "payload::read_nonzero",
    "payload::put_le", "payload::get_le", "payload::put_prefix", "payload::get_prefix",
    "encoder::write_tag", "encoder::write_count", "encoder::write_length",
    "payload::write_tag", "payload::write_count", "payload::write_length", "payload::read_tag",
}

WRITERS = {n for n in NAMES if n.split('::')[1].startswith(('write_', 'put_'))} | {
    'frame::write_word','payload::write_wide','payload::write_char','encoder::write_char',
    'payload::write_bool','encoder::write_bool',
}


def obligation(image, core, fid, pc, body, bound=None, witness=None):
    by_steps = {}

    def returned(guard, counts):
        # The interpreter increments the current PC before executing it. Its
        # branch forks copy the visit counts, including on infeasible paths.
        steps = sum(counts.values())
        by_steps.setdefault(steps, []).append(guard)

    terms, _, rejected = equivalence(core, fid, body, pc, image, record_return=returned)
    fn = core["fns"][fid]
    values, _, domain = inputs(core, fn, terms)
    domain = contract_domain(fn, terms, values, domain)
    require(bool(by_steps), "no finite scalar return paths")
    budget = max(by_steps) if bound is None else bound
    choices = []
    for steps, guards in sorted(by_steps.items()):
        active = boolean(False)
        for guard in guards:
            active = terms.either(active, guard)
        choices.append(terms.bind(f"{active.name} && decide (({steps} : Nat) ≤ {budget})", 0))
    # Balance the disjunction; sequential elaboration of a deeply nested
    # coverage test needlessly duplicates the reductions of shared terms.
    while len(choices) > 1:
        choices = [terms.either(choices[i], choices[i+1]) if i+1 < len(choices) else choices[i]
                   for i in range(0, len(choices), 2)]
    claim = terms.either(terms.no(domain), choices[0])
    # Only the path guards and the ABI contract occur in this theorem. Drop
    # value/byte expressions used solely by the separate functional proof.
    needed = {claim.name}
    live = []
    for term, expr in reversed(terms.lines):
        if term.name in needed:
            live.append((term, expr))
            needed.update(re.findall(r"\bv[0-9]+\b", expr))
    terms.lines = live[::-1]
    tactic = "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 240})"
    source = ("import Std.Tactic.BVDecide\nimport Lean\nset_option maxHeartbeats 0\n"
              "set_option maxRecDepth 65536\nset_option linter.unusedVariables false\n")
    if witness is None:
        source += terms.theorem("entryFinishes", claim, tactic)
    else:
        args, expected = witness
        require(set(args) == terms.vars.keys() and terms.memory and not terms.extra_memories,
                "mutation witness disagrees with the entry inputs")
        values = " ".join(str(args[k]) for k in terms.vars) + " (fun _ => 0)"
        source += (f"def covered {terms.binders()} : Prop :=\n  {terms.proposition(claim)}\n"
                   f"theorem concreteWitness : {' ' if expected else '¬'} covered {values} := by unfold covered; decide +kernel\n")

    return source, {"pc":pc, "instruction_bound_including_ret":budget,
                    "finite_return_paths_lifted":sum(map(len,by_steps.values())),
                    "path_lengths":sorted(by_steps), "unreturned_paths_excluded_by_coverage":rejected}


def selected_entries(image, core):
    selected = []
    for fid, (pc, data) in image.core_entries(core).items():
        name = "::".join(core["fns"][fid]["name"][k] for k in ("module","name"))
        if name in NAMES:
            selected.append((name, fid, pc, data))
    require({e[0] for e in selected} == NAMES, "incomplete scalar leaf inventory")
    return selected


def lift_entry(image, core, entry):
    name, fid, pc, data = entry
    for i, word in enumerate(words(data)):
        require(word >> 26 != 37 and word & 0xfffffc1f != 0xd63f0000, "unexpected call in scalar leaf")
        if word >> 26 == 5:
            require(0 <= 4*(i+signed(word%2**26,26)) < len(data), "unexpected scalar tail call")
    source, row = obligation(image, core, fid, pc, data)
    row["internal_callees"] = list(linked_callees(core, name, data, pc, image))
    row["proof_sha256"] = sha(source.encode())
    row["machine_sha256"] = sha(data)
    return source, row


def run(image, core, out, replay=None):
    out = out.resolve()
    replay = replay.resolve() if replay is not None else None
    out.mkdir(parents=True,exist_ok=True)
    selected = selected_entries(image, core)

    def prove(entry):
        name = entry[0]
        source, row = lift_entry(image, core, entry)
        folder = name.replace("::","-")
        lean(out/folder, "ScalarProgress", source, sat=True, previous=replay/folder if replay else None)
        return name, row
    with ThreadPoolExecutor(max_workers=3) as workers:
        result = dict(workers.map(prove, selected))
    require(result.keys()==NAMES, "missing scalar progress entries")
    report = {"image_sha256":sha(image.data), "entries":result,
              "domain":"typed ABI and regenerated Core preconditions; each returning path includes all modeled memory bounds",
              "method":"symbolic instruction execution, kernel-checked coverage of bounded RET paths and independent RUP replay",
              "units":"linked instructions from entry through RET; all qualified entries are leaves"}
    write_json(out/"scalar-progress.json",report)
    return report


def scalar_events(image, core, entry):
    """Record events from the independent Core and linked-instruction observer."""
    from release.link_slot_memory import proposed_kind
    from core_expr import typename
    fid, (pc, body) = entry
    fn = core['fns'][fid]
    visits, returns, accesses = set(), [], set()

    def returned(guard, counts):
        visits.update(pc+4*i for i in counts)
        returns.append(guard)

    def store(site, guard, index, width, cap):
        accesses.add((site, guard.name, index.name, width, cap.name))

    terms, _, rejected = equivalence(core, fid, body, pc, image, returned, record_slice_store=store)
    values, _, abi = inputs(core, fn, terms)
    domain = contract_domain(fn, terms, values, abi)
    coverage = boolean(False)
    for guard in returns:
        coverage = terms.either(coverage, guard)
    return dict(fid=fid, start=pc, binders=terms.binders(), vars=list(terms.vars),
                memory=terms.memory, extra=sorted(terms.extra_memories),
                lines=[[v.name, typename(v.width), rhs] for v, rhs in terms.lines],
                roots=[domain.name, coverage.name], events=list(accesses),
                indirect=[pc+4*i for i, w in enumerate(words(body)) if proposed_kind(w)=='indirect'],
                visits=sorted(visits), returns=len(returns), excluded=sorted(rejected))

SLOT_MODELS = HERE/'slot_claims'
ACCESS = SLOT_MODELS/'Access.lean.inc'
PROOFS = [ACCESS, *(SLOT_MODELS/(name+'.lean.inc') for name in ('Bounds','Spill','Physical'))]


def project_slots(image, core, entry):
    body = entry[1][1]
    data = scalar_events(image, core, entry)
    bounds, saved, physical, row = json.loads(run_checker("release/slot_claims", ["--scalar"],
                                              [encoded(data), body], trailing=PROOFS))
    row['machine_sha256'] = sha(body)
    return bounds, saved, physical, row


def prove_slots(image, core, entry, out):
    fid = entry[0]
    name = '::'.join(core['fns'][fid]['name'][k] for k in ('module','name'))
    part = out/name.replace('::','-')
    source, saved, _, row = project_slots(image, core, entry)
    ns = 'SlotScalar'+str(fid)
    verify_frame(part, ns+'Proof', ns+'.checked', source, namespace_audit=True)
    composed = compile_module(part, ns+'Spill', saved, [part])
    row.update(saved_bytes_sha256=composed,
               source_sha256=sha((part/(ns+'Proof.lean')).read_bytes()),
               lrat_sha256=sha((part/'refutation.lrat').read_bytes()))
    return name, row


def check_store_control(image, core, out):
    """Trace both sides of the one-byte control in memory and check the two Lean verdicts."""
    fid, (start, body) = next((fid, entry) for fid,entry in image.core_entries(core).items()
        if core['fns'][fid]['name'] == {'module':'payload','name':'write_bool'})
    insns = words(body)
    index, = [i for i,w in enumerate(insns) if w == 0x38216909]
    # STRB W9,[X8,X1] uses the cursor. X2 holds the incoming Boolean.
    insns[index] = 0x38226909
    mutated = b''.join(w.to_bytes(4,'little') for w in insns)
    data = dict(pc=start+4*index, original=scalar_events(image,core,(fid,(start,body))),
                changed=scalar_events(image,core,(fid,(start,mutated))))
    source = run_checker("release/slot_claims", ["--control"], [encoded(data), body], trailing=[ACCESS])
    proof = compile_module(out, 'ScalarStoreMutation', source.decode(), [out])
    return dict(pc=start+4*index,original=hex(0x38216909),mutated=hex(insns[index]),proof_sha256=proof)


def slots(image, corepath, out, names=WRITERS):
    out = out.resolve()
    raw = corepath.read_bytes()
    core = json.loads(raw)
    entries = [(fid,row) for fid,row in image.core_entries(core).items()
               if '::'.join(core['fns'][fid]['name'][s] for s in ('module','name')) in names]
    require(len(entries) == len(names), 'missing requested scalar writer')
    with ThreadPoolExecutor(max_workers=2) as pool:
        rows = dict(pool.map(lambda entry: prove_slots(image, core, entry, out),entries))
    report = dict(image_sha256=sha(image.data),core_sha256=sha(raw),entries=rows,
                  store_mutation=check_store_control(image,core,out))
    write_json(out/'link-slot-scalars.json',report)
    return report


def physical_entries(image, core, scalar, models):
    """Use the independently checked byte decoder in the direct-stack proof archive."""
    out = scalar.resolve()
    direct = models.resolve()
    paths = [out,direct]
    memory = compile_module(out, 'StoreEffects', (HERE/'store_effects.lean.inc').read_text(), paths)
    common = compile_module(out, 'SlotScalarStore', (HERE/'slot_scalar_store.lean.inc').read_text(), paths)
    raw = (out/'link-slot-scalars.json').read_bytes()
    baseline = json.loads(raw)
    require(baseline['image_sha256'] == sha(image.data), 'different scalar proof image')
    done = {}
    for fid, entry in image.core_entries(core).items():
        name = '::'.join(core['fns'][fid]['name'][k] for k in ('module','name'))
        if name not in baseline['entries']:
            continue
        part = out/name.replace('::','-')
        _, _, physical, row = project_slots(image,core,(fid,entry))
        ns = 'SlotScalar'+str(fid)
        previous = baseline['entries'][name]
        require(all(previous[k] == v for k,v in row.items()) and
                previous['source_sha256'] == sha((part/(ns+'Proof.lean')).read_bytes()) and
                previous['saved_bytes_sha256'] == sha((part/(ns+'Spill.lean')).read_bytes()),
                'different scalar events or compiled spill proof')
        done[name] = compile_module(part, ns+'Native', physical, [part,*paths])
    require(set(done) == set(baseline['entries']), 'missing physical scalar store proof')
    record = dict(image_sha256=sha(image.data), source_receipt_sha256=sha(raw), model_sha256=memory,
                  common_sha256=common,proofs=done)
    write_json(out/'physical-scalar-stores.json',record)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key,type=Path)
    parser.add_argument("--replay",type=Path)
    parser.add_argument("--slots",action="store_true",help="prove scalar store bounds and saved-byte preservation")
    parser.add_argument("--only",action="append",choices=sorted(WRITERS),help="repeatable writer filter for --slots")
    parser.add_argument("--physical",type=Path,metavar="DIRECT",help="use the direct-stack archive to check physical stores")
    args = parser.parse_args()
    if args.slots:
        if args.replay:
            parser.error("--replay applies to scalar progress")
        image = Image(args.image)
        ans = slots(image, args.core, args.out, set(args.only) if args.only else WRITERS)
        if args.physical:
            physical_entries(image, json.loads(args.core.read_bytes()), args.out, args.physical)
        print("Checked",len(ans["entries"]),"scalar writers")
    else:
        if args.only or args.physical:
            parser.error("--only and --physical require --slots")
        ans = run(Image(args.image),json.loads(args.core.read_bytes()),args.out,args.replay)
        print("Checked",len(ans["entries"]),"scalar progress bounds")
