import BorrowSequenceCore

/-! Boolean verification of one procedure invocation. A failed forecast
rejects the entire block, even if there are no further operations. Universal
acceptance over a program is exactly its coverage condition. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence
open Windows
set_option maxHeartbeats 4000000

def pass (d : Env) (i : Nat) (f : Proc) : Block → Frame → Bool
  | .done xs,s => (scan d.types f.slots f.formals xs s).isSome
  | .call xs _ p rest,s =>
    match scan d.types f.slots f.formals xs s, d.lookup p.id with
    | some saved,some child =>
      acceptsCall d i f child p saved &&
        (forecast d p saved).any (pass d i f rest)
    | _,_ => false

def Accepts (d : Env) :=
  ∀ i f, d.lookup i = some f → ∀ s, Starts d.toWorld f s → pass d i f (d.code i) s = true

variable {d : Env} {i : Nat} {f : Proc} {block : Block} {s : Frame}

theorem passes (h : pass d i f block s = true) : conditions d i f block s := by
  induction block generalizing s with
  | done => exact h
  | call xs site p rest ih =>
    rw [pass] at h
    split at h
    · rename_i saved child ran link
      obtain ⟨ok,yes⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨_,_,ran,link,ok,?_⟩
      intro t predicted
      rw [predicted] at yes
      exact ih yes
    · contradiction

theorem required (all : AllGoals (program d)) (valid : Valid d.types f.slots s)
    (h : conditions d i f block s) : pass d i f block s = true := by
  induction block generalizing s with
  | done => exact h
  | call xs site p rest ih =>
    obtain ⟨saved,child,ran,link,call,tail⟩ := h
    obtain ⟨_,typed,_⟩ := scanned valid ran i
    obtain ⟨_,bindings,protect,forms,entry⟩ := prepared typed call
    obtain ⟨_,out,final,_⟩ := conclude all link entry
    obtain ⟨u,after,_,res⟩ :=
      respond bindings typed protect final.typed (final.returns.reindex forms)
    have predicted := predicted link final res
    have ok := ih after (tail _ predicted)
    rw [pass,ran,link]
    simp only [call,predicted,Option.any,ok,Bool.and_self]

theorem accepts_iff : Accepts d ↔ Covers d := by
  constructor
  · exact fun h i f lookup s start => passes (h i f lookup s start)
  · exact fun h i f lookup s start =>
      required (allGoals h) start.valid (h i f lookup s start)

theorem accepted (ok : Accepts d) : Entire d := entire (accepts_iff.mp ok)

theorem acceptedBytes {raw : CoreBytes.Bytes} {g : Graph} {rank : Nat → Nat}
    (r : Received raw g) (h : Accepts (g.env rank)) :
    (∃ p, CoreBytes.Projected raw Schema.decode p) ∧
      ∀ p, CoreBytes.Projected raw Schema.decode p →
        graph p = some g ∧ Entire (g.env rank) :=
  fromBytes r (accepts_iff.mp h)

end Makoto.S1.Loans.Nested.Borrow.Sequence
