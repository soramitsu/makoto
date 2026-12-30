import DataFullRule

/-! A cut specifies both the live machine and its actual memory.
    Reducing the driver fuel to the cut preserves the starting stock,
    tape, inputs and budget. The next source step has not happened yet. -/
namespace Makoto.S1.Raw.Full.Recorded
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C S V E : Type} {cur : Cursor C} {m : Engine S V E} {p : Program}
    {f : Func} {b : Budget} {n i : Nat} {c z : Config C} {s t : S} {d : Reply S V}
    {out : Answer C S V}

def Cut (cur : Cursor C) (m : Engine S V E) (p : Program) (f : Func) (b : Budget)
    (c : Config C) (s : S) (out : Answer C S V) (i : Nat) (z : Config C) (t : S) :=
  Live cur m p f b i c s z t ∧
  run cur p b c (out.choices.take i) = (.running,z) ∧
  (s :: out.history)[i]? = some t

def Next (cur : Cursor C) (m : Engine S V E) (p : Program) (f : Func) (b : Budget)
    (out : Answer C S V) (i : Nat) (z : Config C) (t : S) (d : Reply S V) :=
  let e := step cur p b d.advice z
  out.choices[i]? = some d.advice ∧ out.history[i]? = some d.data ∧
  spent cur b z = false ∧ effectAt cur m p f t z.live.stack = .ok d ∧
  m.shape p f d.data = true ∧
  ((i+1 < out.choices.length ∧ e.status = .running ∧ d.result = none) ∨
   (i+1 = out.choices.length ∧ e.status = .returned ∧ d.result = some out.value ∧
    e.state = out.state ∧ d.data = out.memory ∧ m.finish p f d.data out.value = true))

theorem atLimit (path : Live cur m p f b i c s z t) :
    drive cur m p f b i c s = .rejected m.limit (place cur z.live.stack) z.ticks := by
  induction path with
  | here => rfl
  | more go _ ih =>
    obtain ⟨effect,shape,status,empty⟩ := go
    have room := unspent (.inl status)
    simp only [drive,room,Bool.false_eq_true,if_false,effect,shape,if_true,status,empty,ih]
    rfl

theorem prepend (go : Go cur m p f b c s d)
    (seen : Cut cur m p f b (step cur p b d.advice c).state d.data out i z t) :
    Cut cur m p f b c s {out with
      choices := d.advice :: out.choices
      history := d.data :: out.history} (i+1) z t := by
  obtain ⟨path,played,read⟩ := seen
  refine ⟨.more go path,?_,?_⟩
  · simp [run,go.2.2.1,continuing,played]
  simpa using read

theorem shift {first : Reply S V} (next : Next cur m p f b out i z t d) :
    Next cur m p f b {out with
      choices := first.advice :: out.choices
      history := first.data :: out.history} (i+1) z t d := by
  simpa [Next] using next

#print axioms atLimit
#print axioms prepend
#print axioms shift
end Makoto.S1.Raw.Full.Recorded
