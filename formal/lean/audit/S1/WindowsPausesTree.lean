import WindowsPrefixConstruction

/-! Use a finite work list of pending input prefixes. If both paths
    consume only the supplied prefix, its whole cylinder is covered.
    Otherwise refine just this prefix, retaining EOF as an ordinary
    branch with all 257 possible successors. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Prefix (Word symbols oracle Agree)

def children (xs : Word) := symbols.map (fun v => xs ++ [v])

variable {A : Type}

/-- The work budget bounds probes, including internal nodes. A failed
    sample never removes an input from the pending set. -/
def walk (run : Word → Option (Nat × A)) : Nat → List Word → Option (List (Word × A))
  | _, [] => some []
  | 0, _::_ => none
  | n+1, x::xs => do
    let (used,a) ← run x
    if used ≤ x.length then
      return (x,a) :: (← walk run n xs)
    else
      walk run n (children x ++ xs)

def fits (i : Calls.Oracle) (x : Word) : Bool :=
  decide (x = List.ofFn (fun j : Fin x.length => i j.val))

theorem matchWord {i : Calls.Oracle} {x : Word} :
    fits i x = true ↔ Agree x.length (oracle x) i := by
  rw [fits,decide_eq_true_eq]
  constructor
  · intro h j lt
    have hit := congrArg (fun v : Word => v[j]?) h
    simp [lt] at hit
    simp [oracle,lt,hit]
  intro a
  apply List.ext_getElem (by simp)
  intro j hj _
  simpa [oracle,hj] using a j hj

theorem nextWord (i : Calls.Oracle) (x : Word) (v : Option UInt8) :
    fits i (x ++ [v]) = (fits i x && decide (v = i x.length)) := by
  apply Bool.eq_iff_iff.mpr
  rw [matchWord,Bool.and_eq_true,matchWord,decide_eq_true_eq]
  simp only [Agree,List.length_append,List.length_cons,List.length_nil]
  constructor
  · intro h
    refine ⟨fun j lt => ?_,?_⟩
    · simpa [oracle,List.getElem?_append_left lt] using h j (by omega)
    · simpa [oracle] using h x.length (by omega)
  rintro ⟨h,rfl⟩ j lt
  by_cases early : j < x.length
  · simpa [oracle,List.getElem?_append_left early] using h j early
  have : j = x.length := by omega
  simp [this,oracle]

theorem oneBranch (i : Calls.Oracle) (x : Word) :
    ((children x).filter (fits i)).length = (if fits i x then 1 else 0) := by
  rw [children,List.filter_map]
  simp only [Function.comp_def,nextWord]
  cases fits i x with
  | false => simp
  | true =>
    simp only [Bool.true_and,List.length_map]
    have h : (Prefix.symbols.filter (fun v => decide (v = i x.length))) = [i x.length] := by
      let pred := fun v : Option UInt8 => decide (v = i x.length)
      have mem : i x.length ∈ Prefix.symbols.filter pred :=
        List.mem_filter.mpr ⟨Prefix.alphabet _,by simp [pred]⟩
      have single : ∀ a ∈ Prefix.symbols.filter pred, a = i x.length :=
        fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
      have nd := Prefix.symbolOrder.filter pred
      change Prefix.symbols.filter pred = _
      generalize Prefix.symbols.filter pred = vs at *
      cases vs with
      | nil => contradiction
      | cons a tail =>
        have e := single a List.mem_cons_self
        cases tail with
        | nil => rw [e]
        | cons b tail =>
          have other := single b (by simp)
          exact False.elim ((List.nodup_cons.mp nd).1 (by simp [e,other]))
    simp [h]

#print axioms matchWord
#print axioms nextWord
#print axioms oneBranch
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
