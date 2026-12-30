import DataRankedExtend
import DataSpecExtend

/-! Preserve every interpretation of a prefix whose equations use
    only prefix declarations. New declarations can use those equations
    and any groups accepted by the descent check. The type declarations
    are unchanged and the program must keep the same slice limit. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Prefix
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def part (p : Program) (n : Nat) : Program := {p with specFns := p.specFns.take n}
def fixed (n i : Nat) : Bool := decide (i < n)

def check (p : Program) (n : Nat) (u : Plan) : Bool :=
  decide (n ≤ p.specFns.length) && wide (part p n) == wide p &&
    (part p n).specFns.all (fun f => says (fixed n) f.body) &&
    Extend.scanRest p (fixed n) u

variable {p : Program} {n i : Nat} {f : SpecFn} {xs : List Image}
    {u : Plan} {M N : Meaning}

theorem selected : (part p n).specFns[i]? = some f ↔ p.specFns[i]? = some f ∧ i < n := by
  simp only [part,List.getElem?_take]
  split <;> simp_all

theorem equations (layout : wide (part p n) = wide p) :
    Follows (part p n) M ↔ Extend.Holds p (fixed n) M := by
  constructor
  · intro sat j g vs atFn chosen
    have prefixEq := sat j g vs (selected.mpr ⟨atFn,of_decide_eq_true chosen⟩)
    rw [mean.withLayout (p := part p n) (q := p) rfl layout] at prefixEq
    exact prefixEq
  · intro sat j g vs here
    obtain ⟨atFn,chosen⟩ := selected.mp here
    rw [mean.withLayout (p := part p n) (q := p) rfl layout]
    exact sat j g vs atFn (decide_eq_true chosen)

theorem restrict (checked : check p n u = true) (sat : Follows p M) :
    Follows (part p n) M := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at checked
  exact (equations checked.1.1.2).mpr fun i f xs hit _ => sat i f xs hit

theorem extend (checked : check p n u = true) (base : Follows (part p n) M) :
    ∃ m, Follows p m ∧ Same m M (fixed n) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨⟨_,layout⟩,closed⟩,later⟩ := checked
  refine ⟨_,Extend.follows (Extend.scanned later) ?_,Extend.same _ _ M _⟩
  intro B same i f xs hit yes
  obtain ⟨val,truth⟩ := same i yes
  have inside : (part p n).specFns[i]? = some f := selected.mpr ⟨hit,of_decide_eq_true yes⟩
  have known := List.all_eq_true.mp closed f (List.mem_of_getElem? inside)
  have eq := same.mean (p := p) f.body (.given f xs) known
  rw [val,truth,eq]
  exact (equations layout).mp base i f xs hit yes

theorem possible (checked : check p n u = true) :
    (∃ m, Follows p m) ↔ ∃ b, Follows (part p n) b := by
  constructor
  · rintro ⟨m,valid⟩
    exact ⟨m,restrict checked valid⟩
  · rintro ⟨b,prefixEq⟩
    obtain ⟨m,valid,_⟩ := extend checked prefixEq
    exact ⟨m,valid⟩

theorem unique (checked : check p n u = true) (same : Same M N (fixed n))
    (a : Follows p M) (b : Follows p N) (i : Nat) (xs : List Image)
    (inside : i < p.specFns.length) :
    @Meaning.value M i xs = @Meaning.value N i xs ∧
      @Meaning.truth M i xs = @Meaning.truth N i xs :=
  Extend.unique (Extend.scanned (Bool.and_eq_true_iff.mp checked).2) same a b i xs inside

#print axioms restrict
#print axioms extend
#print axioms possible
#print axioms unique
end Makoto.S1.Raw.Full.Goal.Ranked.Prefix
