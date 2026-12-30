import DataRankedResidual

/-! Closed sets of ranked equations have unique answers even when
    other definitions admit several interpretations or none. Keep
    the original declaration numbers and program layout. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Independent
open Schema Extend
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def check (p : Program) (fixed : Nat → Bool) (u : Plan) : Bool :=
  scanRest p fixed u && p.specFns.zipIdx.all fun (f,i) => fixed i || says (rest fixed) f.body

variable {p : Program} {fixed : Nat → Bool} {u : Plan} {M N : Meaning}

theorem existsMeaning (ok : check p fixed u = true) : ∃ M, Extend.Holds p (rest fixed) M :=
  ⟨_,Extend.solved (scanned (Bool.and_eq_true_iff.mp ok).1) ⟨fun _ _ => .unit,fun _ _ => False⟩⟩

@[reducible] def overlay (fixed : Nat → Bool) (M N : Meaning) : Meaning :=
  ⟨fun i => if fixed i then @Meaning.value M i else @Meaning.value N i,
   fun i => if fixed i then @Meaning.truth M i else @Meaning.truth N i⟩

theorem keep (fixed : Nat → Bool) (M N : Meaning) : Same (overlay fixed M N) N (rest fixed) := by
  intro i h
  have miss : fixed i = false := by simpa [rest] using h
  exact ⟨if_neg (by simp [miss]),if_neg (by simp [miss])⟩

theorem transfer
    (ok : (p.specFns.zipIdx.all fun (f,i) => fixed i || says (rest fixed) f.body) = true)
    (right : Extend.Holds p (rest fixed) N) (M : Meaning) :
    Extend.Holds p (rest fixed) (overlay fixed M N) := by
  intro i f xs hit take
  obtain ⟨val,truth⟩ := keep fixed M N i take
  have row := List.all_eq_true.mp ok (f,i)
    (List.mem_zipIdx_iff_getElem?.mpr hit)
  have miss : fixed i = false := by simpa [rest] using take
  have calls : says (rest fixed) f.body = true :=
    (Bool.or_eq_true_iff.mp row).resolve_left (by simp [miss])
  have eq := (keep fixed M N).mean (p := p) f.body (.given f xs) calls
  rw [val,truth,eq]
  exact right i f xs hit take

theorem unique (ok : check p fixed u = true)
    (left : Extend.Holds p (rest fixed) M) (right : Extend.Holds p (rest fixed) N) :
    Same M N (fun i => Residual.declared p i && rest fixed i) := by
  have base : Same M (overlay fixed M N) fixed := by
    intro i hit
    exact ⟨(if_pos hit).symm,(if_pos hit).symm⟩
  intro i chosen
  obtain ⟨hit,take⟩ := Bool.and_eq_true_iff.mp chosen
  have eq := fun xs => uniqueRest (scanned (Bool.and_eq_true_iff.mp ok).1) base left
    (transfer (Bool.and_eq_true_iff.mp ok).2 right M) i xs (of_decide_eq_true hit)
  obtain ⟨val,truth⟩ := keep fixed M N i take
  exact ⟨(funext fun xs => (eq xs).1).trans val,(funext fun xs => (eq xs).2).trans truth⟩

theorem follows (ok : check p fixed u = true) (left : Follows p M) (right : Follows p N) :
    Same M N (fun i => Residual.declared p i && rest fixed i) :=
  unique ok (fun i f xs hit _ => left i f xs hit) (fun i f xs hit _ => right i f xs hit)

#print axioms existsMeaning
#print axioms transfer
#print axioms unique
#print axioms follows
end Makoto.S1.Raw.Full.Goal.Ranked.Independent
