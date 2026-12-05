"""Certify the byte footprint of frame::write_header on both source-valid ARM64 paths."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_expr import boolean, typename
from flow import linkage, words
from frame_kernel import verify
from header_write import Header, bind
from macho import Image, require
from norito import sha, write_json
from prepared_frame import Stack, lit
from release.link_slot_memory import proposed_kind


class HeaderWindows(Header):
    """Record effective addresses from the ordinary symbolic execution and its two callees."""

    def __init__(self, image, callee, imports, padded):
        super().__init__(image, callee, imports, padded)
        self.windows = []
        self.private = []

    def summarize_block(self, symbol, pc, code):
        self.pc = self.image.address(symbol) + 4 * pc
        return super().summarize_block(symbol, pc, code)

    def access(self, addr, size, value=None):
        if value is not None:
            if isinstance(addr, Stack):
                self.private.append((self.pc, addr.offset, size))
            else:
                self.windows.append((self.pc, 'store', addr.term, lit(size).term))
        return super().access(addr, size, value)

    def call(self, dest):
        if dest == self.callee:
            desc = self.reg[0]
            require(isinstance(desc, Stack), 'write_word needs a local slice descriptor')
            begin = self.op(self.access(desc, 8), '+', self.reg[1])
            self.windows.append((self.pc, 'frame::write_word', begin.term, lit(8).term))
        elif self.imports.get(dest) == '_bzero':
            self.windows.append((self.pc, 'bzero', self.reg[0].term, self.reg[1].term))
        super().call(dest)


def definition(state, name, term, ty):
    locals_ = [f'let {v.name} : {typename(v.width)} := {expr}' for v, expr in state.terms.lines]
    body = '\n  '.join([*locals_, term])
    return f'def {name} {state.terms.binders()} : {ty} :=\n  {body}'


def conjunction(state, predicates):
    result = boolean(True)
    for p in predicates:
        result = state.terms.both(result, p)
    return result


MODEL = """
abbrev Addr := BitVec 64
abbrev Mem := Addr → BitVec 8
abbrev Window := Addr × Addr

def fits (out cap : Addr) (r : Window) : Bool :=
  decide (out ≤ r.1) && decide (r.1 ≤ r.1+r.2) && decide (r.1+r.2 ≤ out+cap)

/-- A store or a contracted callee may place arbitrary bytes in its writable range. -/
inductive Effects : List Window → Mem → Mem → Prop where
  | done (a) : Effects [] a a
  | step (change : ∀ p, p < r.1 ∨ r.1+r.2 ≤ p → mid p = a p)
      (rest : Effects rs mid b) : Effects (r::rs) a b

theorem outside {rs a b out cap} (trace : Effects rs a b)
    (inside : rs.all (fits out cap) = true) (p : Addr)
    (away : p < out ∨ out+cap ≤ p) : b p = a p := by
  induction trace with
  | done => rfl
  | @step r mid a rs b change rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at inside
    have h := inside.1
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ih inside.2]; apply change; rcases away with hl | hr
    · exact Or.inl (Nat.lt_of_lt_of_le hl h.1.1)
    · exact Or.inr (Nat.le_trans h.2 hr)
"""


def prove(state, symbol, out, name):
    # The existing executor logs each reached branch predicate and checks both source and
    # machine return values. The footprint theorem checks these predicates again.
    state.claim(symbol)
    accepted = conjunction(state, (w.term for w in state.domain))
    branches = conjunction(state, state.goals)
    win = '[' + ', '.join(f'({addr.name}, {width.name})' for _, _, addr, width in state.windows) + ']'
    args = ' '.join(state.terms.vars)
    fields = state.terms.binders()
    src = [f'namespace {name}', MODEL,
           definition(state, 'domain', accepted.name, 'Bool'),
           definition(state, 'guards', branches.name, 'Bool'),
           definition(state, 'windows', win, 'List Window'),
           f"""theorem checked {fields} (valid : domain {args} = true) :
    guards {args} = true ∧ (windows {args}).all (fits out capacity) = true := by
  unfold domain at valid
  unfold guards windows fits
  simp only [List.all_cons, List.all_nil]
  bv_decide (config := {{binaryProofs := false, trimProofs := false, timeout := 180}})

theorem savedBytes {fields} (top : Addr)
    (valid : domain {args} = true) (separate : out+capacity ≤ top-8 ∨ top ≤ out)
    (a b : Mem) (trace : Effects (windows {args}) a b)
    (p : Addr) (lo : top-8 ≤ p) (hi : p < top) : b p = a p := by
  apply outside trace (checked {args} valid).2
  rcases separate with hl | hr
  · exact Or.inr (Nat.le_trans hl lo)
  · exact Or.inl (Nat.lt_of_lt_of_le hi hr)
end {name}
"""]
    module = name + 'Candidate'
    src.append(f'''open Lean in
run_cmd do
  let allowed ← collectAxioms `{name}.checked
  for dep in ← collectAxioms `{name}.savedBytes do
    unless allowed.contains dep || #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "saved-byte composition introduces a dependency"
''')
    verify(out, module, name + '.checked', '\n'.join(src), namespace_audit=True)
    return {
        'module': module,
        'proof_source_sha256': sha((out / (module + '.lean')).read_bytes()),
        'replayed_lrat_sha256': sha((out / 'refutation.lrat').read_bytes()),
        'reached_pcs': sorted(state.image.address(sym) + 4 * i for sym, i in state.seen),
        'public_writes': [{'pc': pc, 'kind': kind} for pc, kind, _, _ in state.windows],
        'stack_writes': sorted(set(state.private)),
    }


def run(image, corepath, out):
    out = out.resolve()
    raw = corepath.read_bytes()
    sym, callee = bind(image, json.loads(raw))
    imports, _ = linkage(image)
    start, body = image.symbol(sym)
    code = words(body)
    static = {start + 4*i for i, w in enumerate(code) if proposed_kind(w) == 'indirect'}
    paths = {}
    reached, writes = set(), set()
    for padded, trace in [(False, 'Plain'), (True, 'Padded')]:
        state = HeaderWindows(image, callee, imports, padded)
        proof = prove(state, sym, out / trace, 'HeaderSlot' + trace)
        paths[trace] = proof
        reached.update(proof['reached_pcs'])
        writes.update(p for p, kind, _, _ in state.windows if kind == 'store')
    require(static & reached == writes, 'reached an unaccounted indirect store')
    receipt = dict(image_sha256=sha(image.data), core_sha256=sha(raw), start=start,
                   instructions=len(code), indirect_store_pcs=sorted(static),
                   reached_indirect_stores=sorted(writes),
                   unreachable_on_source_domain=sorted(static-reached), paths=paths,
                   preconditions=['40 ≤ start ≤ capacity, 16-byte schema, disjoint valid slices',
                                  'layout is the declared enum, payload ≤ 64 MiB, nonwrapping slices',
                                  'caller writable output loan separated from the live 8-byte saved LR slot'],
                   callee_effects=['frame::write_word writes its 8-byte output field', 'Darwin bzero writes its requested range'])
    write_json(out / 'link-slot-header.json', receipt)
    return receipt


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('image', 'core', 'out'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    result = run(Image(args.image), args.core, args.out)
    print(len(result['indirect_store_pcs']), len(result['reached_indirect_stores']),
          len(result['unreachable_on_source_domain']))
