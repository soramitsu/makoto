import HostProjectedCursorIndex

/-! Map each live cut to its remaining source statements. The
    original advice, observed effects, memory and result are shared
    by both runs, including the complete saved call stack projection. -/
namespace Makoto.S1.Raw.Full.Recorded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C S V E : Type} {cur : Cursor C} {m : Engine S V E} {p : Program}
    {f : Func} {b : Budget} {n i : Nat} {c z : Config C} {s t : S} {d : Reply S V}
    {out : Answer C S V}

def erased (cur : Cursor C) (out : Answer C S V) : Answer Block S V :=
  ⟨erase cur out.state,out.memory,out.value,out.choices,out.history⟩

theorem live (path : Live cur m p f b i c s z t) :
    Live source m p f b i (erase cur c) s (erase cur z) t := by
  induction path with
  | here => exact .here ..
  | @more n c z s t d go _ ih =>
    obtain ⟨effect,shape,status,empty⟩ := go
    refine .more (d := d) ⟨?_,shape,?_,empty⟩ ?_
    · exact (fetching (cur := cur) (m := m) (p := p) (f := f) s c.live.stack).1.trans effect
    · rw [← simulation cur]
      exact status
    rw [← simulation cur]
    exact ih

theorem cut (ok : Cut cur m p f b c s out i z t) :
    Cut source m p f b (erase cur c) s (erased cur out) i (erase cur z) t := by
  refine ⟨live ok.1,?_,ok.2.2⟩
  change run source p b (erase cur c) (out.choices.take i) = _
  rw [← projects cur,ok.2.1]
  rfl

theorem next (ok : Next cur m p f b out i z t d) :
    Next source m p f b (erased cur out) i (erase cur z) t d := by
  obtain ⟨choice,store,room,effect,shape,rest⟩ := ok
  refine ⟨choice,store,?_,?_,shape,?_⟩
  · rw [spending,room]
  · exact (fetching (cur := cur) (m := m) (p := p) (f := f) t z.live.stack).1.trans effect
  rw [← simulation cur]
  rcases rest with running | ⟨last,status,result,ctrl,mem,finish⟩
  · exact .inl running
  exact .inr ⟨last,status,result,congrArg (erase cur) ctrl,mem,finish⟩

theorem agrees {why : E} {site ticks : Nat}
    (stop : Stops cur m p f b n z t why site ticks) :
    Stops source m p f b n (erase cur z) t why site ticks := by
  obtain ⟨access,position⟩ := fetching (cur := cur) (m := m) (p := p) (f := f) t z.live.stack
  refine ⟨stop.1.trans position.symm,?_⟩
  rcases stop.2 with empty | ⟨fuel,time,bad⟩
  · exact .inl empty
  refine .inr ⟨fuel,time,?_⟩
  simp only [Fails,spending,show (erase cur z).live.stack =
    z.live.stack.map (eraseCont cur) from rfl,access,← simulation cur,observe]
  exact bad

#print axioms live
#print axioms cut
#print axioms next
#print axioms agrees
end Makoto.S1.Raw.Full.Recorded
