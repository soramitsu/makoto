"""Specialize each independently replayed proposition to the linked put_span effect."""
from pathlib import Path
from saniwa.span_transfer_goals import models, generate

HERE = Path(__file__).parent


def theorem(name, mode, native, source, goal, script):
    args = '(layout : Fin 3) (failed marked : Bool) (heap : Heap) (pos : W) (callee : Callee)'
    return f'''def {name}Native {args} :=
  {native.replace(chr(10), chr(10)+'  ')}
  actual

def {name}Source {args} :=
  {source.replace(chr(10), chr(10)+'  ')}
  expected

theorem {name}Portable : {goal} := by
  {script.rstrip().replace(chr(10), chr(10)+'  ')}

theorem {name}Concrete (layout : Fin 3) (failed marked : Bool) (heap : Heap) (dst cap pos src n : W)
    (mapped : dst.toNat + cap.toNat < 2^64 ∧ src.toNat + n.toNat < 2^64)
    (separate : src.toNat + n.toNat ≤ dst.toNat ∨ dst.toNat + cap.toNat ≤ src.toNat) :
    let compact := {mode}
    let reply := SpanWriter.machine heap dst cap pos src n compact
    let actual := {name}Native layout failed marked heap pos (invoke dst cap src n)
    let after := actual.2.2.2.2
    actual = {name}Source layout failed marked heap pos (invoke dst cap src n) ∧
    (failed = true → after = heap ∧ actual.1 = pos) ∧
    (failed = false →
      SpanWriter.signedPost (view heap dst cap) (view after dst cap) (view heap src n)
        pos.toNat reply.next.toNat compact reply.ok ∧
      (reply.ok = true ↔ pos.toNat + SpanRows.machineWidth compact n.toNat + n.toNat ≤ cap.toNat) ∧
      (reply.ok = false → after = heap ∧ actual.1 = pos) ∧
      (reply.ok = true → payloadBytes heap after dst pos src n compact) ∧
      ∀ a, a < dst.toNat + pos.toNat ∨ dst.toNat + reply.next.toNat ≤ a → after a = heap a) := by
  dsimp only
  have transfer : {name}Native layout failed marked heap pos (invoke dst cap src n) =
      {name}Source layout failed marked heap pos (invoke dst cap src n) :=
    {name}Portable layout failed marked heap pos (invoke dst cap src n)
  refine ⟨transfer, ?_, ?_⟩
  · intro sticky
    rw [transfer]
    simp [{name}Source, sticky]
  · intro active
    rw [transfer]
    simp only [{name}Source, active, Bool.false_eq_true, if_false]
    obtain ⟨post, room, refusal, _, outside⟩ :=
      SpanWriter.verified heap dst cap pos src n ({mode}) mapped separate
    refine ⟨post, room, ?_, calleeBytes heap dst cap pos src n ({mode}) mapped separate, outside⟩
    intro no
    exact ⟨(refusal no).2, by simp [invoke, no]⟩
'''


def module(imagefile, corefile):
    script=(HERE/'span_transfer.lean.inc').read_text()
    goal=generate(imagefile,corefile)
    entries=[]
    for entry,(_,mode,native,source) in models(imagefile,corefile).items():
        name=entry.removeprefix('encoder::write_')
        entries.append(theorem(name,mode,native,source,goal[entry]['proposition'],script))
    return (HERE/'span_transfer_bridge.lean.inc').read_text().replace('ENTRY_THEOREMS','\n'.join(entries))
