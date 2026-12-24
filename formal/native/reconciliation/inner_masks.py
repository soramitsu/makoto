"""Recheck the eleven DecodeBitMasks requests and their guarded transfers."""
import json
from collections import Counter
from pathlib import Path
import re

import execution_replies as replies
import inner_paths
import inner_requests
import operand_proofs as proof
from inner_stream import dims, check

REPORT = "e488ffc0afa1ea35d03ce443d8300956fb7ee35cdb9aeda37a8f393a691633bd"
KIND = "DecodeBitMasks"
FIELD = ["field", 5, 13]
DIRECT = [["field", 22, 1], ["field", 10, 6], ["field", 16, 6]]
WIDTH = ["if", ["eq", ["eq", ["field", 31, 1], ["bits", 1, 1]], ["num", 0]],
         ["num", 32], ["num", 64]]
MODES = dict(sliced=[["slice", lo, w, FIELD] for lo, w in ((12, 1), (0, 6), (6, 6))]
                    + [["num", 1], ["num", 64]],
             logical=DIRECT + [["num", 1], WIDTH], bitfield=DIRECT + [["num", 0], WIDTH])


def project(requests, events, rows):
    result = []
    names = {}
    for i, (decoder, info) in enumerate(events.items()):
        gate, count, early, checks, _ = info
        for j, (_, _, active, action) in enumerate(early):
            if action[:2] != ["helper", KIND]:
                continue
            check(not gate and not checks and active == "e32" and j + 1 == len(early)
                  and action[2] == j, "unmatched mask transfer")
            priors = []
            for _, _, expr, error in early[:-1]:
                check(error[:3] == ["error", "Undefined", ""], "other guard")
                priors.append([expr, error[3]])
            check(decoder not in names, "duplicate mask request")
            names[decoder] = (i, j, count, priors)
    for k, name, j, _, _, args in requests:
        if name != KIND:
            continue
        i, index, count, guards = names.pop(k)
        mode, = [m for m, xs in MODES.items() if xs == args]
        traces = {"sliced": [(3, 6)] if k == "zdecode_DUPM_Z_I__" else [(2, 1)], "logical": [(2, 142)], "bitfield": [(7, 155), (8, 156)]}[mode]
        check(j == index and count == (5 if mode == "sliced" else 1), "wrong request coordinate")
        expected = [[k, a, arg, trace, "bitmasks",
                     ["second_bitmasks" if trace == 155 else "first_bitmasks"]]
                    for a in range(count) for arg, trace in traces]
        check([r for r in rows if r[0] == k] == expected, "changed consumer position")
        result.append([k, i, mode, guards])
    check(not names and Counter(r[2] for r in result) == dict(sliced=4, logical=4, bitfield=3)
          and sum(r[4] == "bitmasks" for r in rows) == 30, "incomplete mask sites")
    return result


def module(records):
    defs, cases = [], []
    for k, i, mode, guards in records:
        tests = ",".join(f'(InnerPaths.{e},.error "Undefined" "" {json.dumps(loc)})'
                         for e, loc in guards)
        defs.append(f'⟨⟨{i},by decide⟩,"{k}",.{mode},[{tests}]⟩')
        cases.append({"sliced": "trivial", "logical": "⟨_,.head _⟩",
                      "bitfield": "⟨_,.tail _ (.tail _ (.head _))⟩"}[mode])
    return """import InnerMaskSafe
namespace NiuePay.InnerMasks
open InnerPaths InnerRequests
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def decoders : List Decoder := [
  """ + ",\n  ".join(defs) + """]

theorem count : decoders.length = 11 := by rfl

theorem exact_requests :
    decoders.map site = sites.filter (fun s => s.name == "DecodeBitMasks") := by rfl

theorem path_rows :
    decoders.map actual = decoders.map (fun d => (⟨early d.prior ++ [last d],[]⟩ : Code)) := by rfl

theorem links (d : Decoder) (mem : d ∈ decoders) : Linked d := by
  refine ⟨?_,List.map_inj_left.mp path_rows d mem⟩
  have found : site d ∈ decoders.map site := List.mem_map_of_mem mem
  rw [exact_requests] at found
  exact (List.mem_filter.mp found).1

theorem guards : ∀ d ∈ decoders, Guarded d := by
  simp only [decoders,List.forall_mem_cons]
  exact ⟨""" + ",".join(cases) + """,fun _ h => by cases h⟩

theorem each {σ : Type} (m : Machine σ) (h : Handlers σ) (s : Store σ)
    (d : Decoder) (mem : d ∈ decoders) (out : InnerLengths.Exit) :
    (∀ c, follow (machine m h d) (actual d) c out s = (s,decision out (outcome m s d))) ∧
    (guardFault m s d.prior = none → Legal (args d.mode m.lengths.word) ∧
      outcome m s d ≠ .error wrongWidth) ∧
    ∀ c t i, follow (machine m h d) (actual d) c out s = (t,.out (.call i)) →
      Normal d.mode m.lengths.word := by
  have link := links d mem
  refine ⟨both m h s d link out,?_,fun c t i hit => (at_call m h s t d link out c i hit).2.2.1⟩
  intro pass
  have ok := legal d (guards d mem) pass
  exact ⟨ok,by rw [outcome,pass]; exact no_assert _ ok⟩

#print axioms count
#print axioms exact_requests
#print axioms path_rows
#print axioms links
#print axioms guards
#print axioms each
end NiuePay.InnerMasks
"""


IMPORTS = """import MaskRows
open NiuePay.InnerMasks NiuePay.ExecutionReplies"""
FALSE = ["decoders.length = 10", "masks 0 63 0 true 64 = .pair 0 0",
         "masks 1 0 0 false 32 = .undefined", "masks 1 63 0 true 64 = .pair 0 0",
         "masks 0 3 31 true 64 = .pair 0 133143986207", "noLength = allOnes"]


def controls(requests, events, positions):
    tests = []
    for label, index, change in (
        ("request index", 0, lambda x: x[0].__setitem__(2, 17)),
        ("rotation field", 0, lambda x: x[0][5][2].__setitem__(1, 4)),
        ("lost helper", 1, lambda x: x["zdecode_AND_Z_ZI__"][2].pop()),
        ("position", 2, lambda x: x[0].__setitem__(2, 21)),
        ("second output", 2, lambda x: next(r for r in x if r[3] == 155).__setitem__(5, []))):
        args = [requests, events, positions]
        args[index] = json.loads(json.dumps(args[index]))
        change(args[index])
        try:
            project(*args)
        except (ValueError, KeyError):
            tests.append(label)
            continue
        raise ValueError("accepted " + label)
    return tests


def main():
    p = proof.parser(__doc__)
    for key in ("operands", "requests", "paths"):
        p.add_argument("--" + key, type=Path, required=True)
    args = p.parse_args()
    _, req = dims.pinned(args.requests, inner_requests.REPORT)
    _, paths = dims.pinned(args.paths, inner_paths.REPORT)
    parent, data = dims.pinned(args.operands / "replies", replies.REPORT)
    requests = json.loads(req["requests.json"])
    events, positions = json.loads(paths["events.json"]), json.loads(data["sites.json"])
    records = project(requests, events, positions)
    tests = controls(requests, events, positions)
    source, c, _ = replies.inputs(args.packet, args.arm)
    throws = re.findall(r'COPY\(sail_string\)\(throw_location, "([^"]+)"\);', c[KIND])
    asserts = re.findall(r'sail_assert\(\w+, "([^"]+)"\);', c[KIND])
    check(throws == ["src/v8_base.sail:30899.8-30899.32", "src/v8_base.sail:30905.8-30905.32"]
          and len(asserts) == 5 and asserts[0] == "src/v8_base.sail:30901.26-30901.27",
          "changed helper exception or assertion")
    projected = replies.masks.project(source, c)
    check(projected == parent["masks"], "paired helper semantics changed")
    files = {}
    for group in (req, paths, {"ExecutionReplies.lean": data["ExecutionReplies.lean"]}):
        for key, raw in group.items():
            if key.endswith(".lean"):
                check(files.setdefault(key[:-5],raw.decode()) == raw.decode(), "changed common module")
    for name in ["InnerMasks", "InnerMaskArithmetic", "InnerMaskTransfer", "InnerMaskPaths",
                 "InnerMaskSafe"]:
        files[name] = (proof.HERE / (name + ".lean")).read_text()
    files["MaskRows"] = module(records)
    report = dict(requests=inner_requests.REPORT, paths=inner_paths.REPORT, replies=replies.REPORT,
                  helper=projected, transfers=len(records), consumers=30,
                  throws=throws, assertions=asserts, mutations=tests)
    print(projected, flush=True)
    proof.seal(args, REPORT, files, dict(decoders=records), report, IMPORTS, FALSE)


if __name__ == "__main__":
    main()
