"""Prove bounded completion of linked scalar codec paths under their source contracts."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_expr import boolean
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


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out"):
        parser.add_argument(key,type=Path)
    parser.add_argument("--replay",type=Path)
    args=parser.parse_args()
    ans=run(Image(args.image),json.loads(args.core.read_bytes()),args.out,args.replay.resolve() if args.replay else None)
    print("Checked",len(ans["entries"]),"scalar progress bounds")
