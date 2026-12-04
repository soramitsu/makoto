"""Protect each byte of saved LR during the bounded native header decoder's indirect option return."""
import argparse
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_expr import Terms, boolean, num
from flow import words
from frame_kernel import verify
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack
from release.link_slot_memory import proposed_kind
from release.link_slot_memory_header import MODEL, definition
from release.streaming_header import Bounded, binding, bounded_cases


ANY_ORDER = """
/-- A concrete trace can visit any finite sequence of the recorded store windows. -/
inductive Uses (allowed : List Window) : Mem → Mem → Prop where
  | done (a) : Uses allowed a a
  | step (member : r ∈ allowed)
      (change : ∀ p, p < r.1 ∨ r.1+r.2 ≤ p → mid p = a p)
      (tail : Uses allowed mid b) : Uses allowed a b

theorem outsideAny {allowed a b out cap} (trace : Uses allowed a b)
    (ok : allowed.all (fits out cap) = true) (p : Addr)
    (away : p < out ∨ out+cap ≤ p) : b p = a p := by
  induction trace with
  | done => rfl
  | @step r mid a b member change tail ih =>
    have span := List.all_eq_true.mp ok r member
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at span
    rw [ih]; apply change
    rcases away with l|r
    · exact Or.inl (Nat.lt_of_lt_of_le l span.1.1)
    · exact Or.inr (Nat.le_trans span.2 r)
"""


class ResultWrites(Bounded):
    def __init__(self, *args):
        super().__init__(*args)
        self.windows = []

    def access(self, addr, size, value=None):
        if value is not None and not isinstance(addr, Stack):
            self.windows.append((self.at_word, addr.term, size))
        return super().access(addr, size, value)


def run(image, corepath, out):
    out = out.resolve()
    raw = corepath.read_bytes()
    entries, binding_hash = binding(image, json.loads(raw))
    ids = {name:row[1] for name,row in entries.items()}
    index, start, data = entries['inspect_header_bounded']
    symbol = f'_mk_fn{index}'
    terms = Terms()
    paths, seen, reached, windows = set(), set(), set(), set()
    cover = boolean(False)
    facts = boolean(True)
    for sample, cap in bounded_cases():
        trace = ResultWrites(image, ids, terms, sample, cap)
        selected, correct, domain = trace.result(symbol)
        paths.add(selected)
        seen.update(trace.seen)
        for i, addr, width in trace.windows:
            reached.add(start+4*i)
            windows.add((addr,width))
        cover = terms.either(cover, selected)
        facts = terms.both(facts, terms.either(terms.no(selected), correct))

    static = {start+4*i for i,w in enumerate(words(data)) if proposed_kind(w)=='indirect'}
    require(seen == {(symbol,j) for j in range(len(data)//4)} and static == reached,
            'bounded header projection missed a word or a caller store')
    # Retain every symbolic definition that the exported control and footprint claims actually use.
    result = trace.dst.term
    no_wrap = terms.op(result, '<=', num(2**64-1-32,64))
    domain = terms.both(domain, no_wrap)
    guarded = terms.both(cover, facts)
    live = {domain.name, guarded.name, *(a.name for a,_ in windows)}
    kept = []
    for v, expression in reversed(terms.lines):
        if v.name in live:
            kept.append((v,expression))
            live.update(re.findall(r'\bv\d+\b',expression))
    terms.lines = list(reversed(kept))
    spans = '[' + ','.join(f'({a.name},{n})' for a,n in sorted(windows,key=lambda x:(x[0].name,x[1]))) + ']'
    args = ' '.join(terms.vars)
    binders = terms.binders()
    name = 'BoundedHeaderSlot'
    source = [f'namespace {name}', MODEL, ANY_ORDER, definition(trace,'domain',domain.name,'Bool'),
              definition(trace,'paths',guarded.name,'Bool'),definition(trace,'windows',spans,'List Window'),
              f'''theorem checked {binders} (valid : domain {args} = true) :
    paths {args} = true ∧ (windows {args}).all (fits result 32) = true := by
  unfold domain at valid
  unfold paths windows fits
  simp only [List.all_cons, List.all_nil]
  bv_decide (config := {{binaryProofs := false, trimProofs := false, timeout := 300}})

theorem savedBytes {binders} (top : Addr)
    (valid : domain {args} = true) (separate : result+32 ≤ top-8 ∨ top ≤ result)
    (a b : Mem) (effects : Uses (windows {args}) a b)
    (p : Addr) (lo : top-8 ≤ p) (hi : p < top) : b p = a p := by
  apply outsideAny effects (checked {args} valid).2
  rcases separate with l|r
  · exact Or.inr (Nat.le_trans l lo)
  · exact Or.inl (Nat.lt_of_lt_of_le hi r)
end {name}
open Lean in
run_cmd do
  let allowed ← collectAxioms `{name}.checked
  for dep in ← collectAxioms `{name}.savedBytes do
    unless allowed.contains dep || #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "unexpected bounded header composition dependency"''']
    module = 'BoundedHeaderSlotCandidate'
    verify(out, module, name+'.checked', '\n'.join(source)+'\n', namespace_audit=True)
    receipt = dict(image_sha256=sha(image.data), core_sha256=sha(raw), core_binding_sha256=binding_hash,
                   module_sha256=sha((out/(module+'.lean')).read_bytes()), lrat_sha256=sha((out/'refutation.lrat').read_bytes()),
                   start=start, instructions=len(data)//4, symbolic_paths=len(paths), indirect_store_pcs=sorted(static),
                   writable_result_size=32, precondition='nonwrapping 32-byte exclusive result and immutable input slices')
    write_json(out/'link-slot-header-result.json',receipt)
    return receipt


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out'):
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    result=run(Image(args.image),args.core,args.out)
    print(result['instructions'],result['symbolic_paths'],len(result['indirect_store_pcs']))
