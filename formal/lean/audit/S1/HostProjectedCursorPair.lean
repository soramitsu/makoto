import HostProjectedCursorFuel

/-! The two driver executions agree at every cut. A shorter
    driver stops at that cut in both executions. A longer driver
    cannot add another observation after the return. -/
namespace Makoto.S1.Raw.Full.Recorded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C S V E : Type} {cur : Cursor C} {m : Engine S V E} {p : Program}
    {f : Func} {b : Budget} {n i : Nat} {c z : Config C} {s t : S} {d : Reply S V}
    {out : Answer C S V}

def Trace (cur : Cursor C) (m : Engine S V E) (p : Program) (f : Func) (b : Budget)
    (n : Nat) (c : Config C) (s : S) (out : Answer C S V) :=
  0 < out.choices.length ∧ out.choices.length ≤ n ∧ out.choices.length = out.history.length ∧
  (∀ k, out.choices.length ≤ k →
    drive cur m p f b k c s = .success out ∧
    drive source m p f b k (erase cur c) s = .success (erased cur out)) ∧
  ∀ i, i < out.choices.length → ∃ z t d,
    Cut cur m p f b c s out i z t ∧ Next cur m p f b out i z t d ∧
    Cut source m p f b (erase cur c) s (erased cur out) i (erase cur z) t ∧
    Next source m p f b (erased cur out) i (erase cur z) t d ∧
    observe cur (step cur p b d.advice z) = step source p b d.advice (erase cur z) ∧
    drive cur m p f b i c s = .rejected m.limit (place cur z.live.stack) z.ticks ∧
    drive source m p f b i (erase cur c) s = .rejected m.limit (place cur z.live.stack) z.ticks

theorem paired (ok : drive cur m p f b n c s = .success out) :
    Trace cur m p f b n c s out := by
  obtain ⟨nonempty,le,same,each⟩ := indexed ok
  refine ⟨nonempty,le,same,?_,?_⟩
  · intro k room
    have done := enough ok room
    refine ⟨done,?_⟩
    rw [← simulates,done]
    rfl
  intro j short
  obtain ⟨state,mem,reply,seen,effect⟩ := each j short
  have limit := atLimit seen.1
  refine ⟨state,mem,reply,seen,effect,cut seen,next effect,simulation ..,limit,?_⟩
  rw [← simulates,limit]
  rfl

def Refused (cur : Cursor C) (m : Engine S V E) (p : Program) (f : Func) (b : Budget)
    (n : Nat) (c : Config C) (s : S) (why : E) (site ticks : Nat) :=
  drive cur m p f b n c s = .rejected why site ticks ∧
  drive source m p f b n (erase cur c) s = .rejected why site ticks ∧
  ∃ i z t, i ≤ n ∧ Live cur m p f b i c s z t ∧
    Live source m p f b i (erase cur c) s (erase cur z) t ∧
    Stops cur m p f b (n-i) z t why site ticks ∧
    Stops source m p f b (n-i) (erase cur z) t why site ticks

theorem refused {why : E} {site ticks : Nat}
    (bad : drive cur m p f b n c s = .rejected why site ticks) :
    Refused cur m p f b n c s why site ticks := by
  obtain ⟨k,state,mem,le,path,stop⟩ := locateFailure bad
  refine ⟨bad,?_,k,state,mem,le,path,live path,stop,agrees stop⟩
  rw [← simulates,bad]
  rfl

#print axioms paired
#print axioms refused
end Makoto.S1.Raw.Full.Recorded
