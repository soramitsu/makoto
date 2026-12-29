import FrameVectorReadStack

/-! Every row emitted by the checked program has enough type and
    origin information for a unique reading. No premise on decoded
    intermediate frames is required. -/

namespace NativeProof.Frames.Vector.Readback
open RuntimeFrame RuntimeEntry RuntimeTrace TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {fs : Signatures} {p : Program} {f : TypedFn} {l : Cursor.Link}
    {callers : List Cursor.Activation} {ticks n : Nat} {frames : List Frame}
    {h : Heap} {x y : World} {rows : Trace.Rows}

def TypedFrames (xs : List Cursor.Activation) : Prop :=
  ∀ a ∈ xs, ∃ ts, Typed ts a.slots

theorem waiting (chain : Raw.Chain fs f l callers) : TypedFrames callers := by
  induction chain with
  | root => simp [TypedFrames]
  | parent _ typed _ _ _ _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_,typed⟩
    exact ih _ old

theorem active (safe : Raw.Safe fs (.active ticks callers)) : TypedFrames callers := by
  cases callers with
  | nil => contradiction
  | cons fr rest =>
    rcases fr with ⟨s,k,link⟩
    obtain ⟨_,_,typed,_,chain⟩ := safe
    intro a mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_,typed⟩
    exact waiting chain _ old

theorem typed (safe : Raw.Events.ReadyAt fs ⟨h,.active ticks frames⟩) :
    TypedStack h frames := by
  intro frame mem
  simp only [Raw.Events.ReadyAt,Events.flip,state,World.read,Storage.Memory.State.read,
    Storage.Machine.project] at safe
  have inStack : flipFrame frame ∈ Events.stack frames :=
    List.mem_map_of_mem (List.mem_reverse.mpr mem)
  obtain ⟨ts,ok⟩ := active safe _
    (List.mem_map_of_mem (List.mem_map_of_mem inStack))
  exact ⟨ts,by simpa [Storage.Activation.project,Frame.read,valuesRead,flipFrame] using ok⟩

theorem reflect {ticks' : Nat} {h' : Heap} {frames' : List Frame}
    (safe : Raw.Events.ReadyAt fs ⟨h,.active ticks frames⟩) (origin : Origin.StackOK h frames)
    (safe' : Raw.Events.ReadyAt fs ⟨h',.active ticks' frames'⟩) (origin' : Origin.StackOK h' frames')
    (same : Trace.snapshot ticks h frames = Trace.snapshot ticks' h' frames') :
    observe ticks h frames = observe ticks' h' frames' :=
  Option.some.inj ((stack (typed safe) origin).symm.trans
    ((congrArg decode same).trans (stack (typed safe') origin')))

theorem emitted (checked : Raw.Checked p fs) (safe : Raw.Events.ReadyAt fs x)
    (origin : Origin.Ready x) (ok : Trace.Emits p x rows y) :
    ∀ row ∈ rows, ∃ ticks h frames, row = Trace.snapshot ticks h frames ∧
      decode row = some (observe ticks h frames) ∧
      ∀ extra, extra ≠ [] → decode (row ++ extra) = none := by
  induction ok with
  | stop => simp
  | step edge _ ih =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,_,_,rfl,stack (typed safe) origin,fun _ more => suffix (typed safe) origin more⟩
    exact ih (Raw.Events.after checked safe ((Raw.Events.pass safe).mp edge))
      (Origin.step origin edge) _ tail

theorem observed {a : Allocator} {c w : List Nat} {answer : Bool} {fuel : Nat}
    (checked : Raw.Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (width : Raw.Events.Words c w n)
    (output : Trace.collect a p fuel (initial h f (params c w n)) [] = some (rows,ticks,answer)) :
    ∀ row ∈ rows, ∃ ticks h frames, row = Trace.snapshot ticks h frames ∧
      decode row = some (observe ticks h frames) ∧
      ∀ extra, extra ≠ [] → decode (row ++ extra) = none := by
  obtain ⟨_,_,_,_,log⟩ := Trace.matched output
  apply emitted checked _ (Origin.entry _ _ _) log
  rw [Raw.Events.ReadyAt,entry]
  exact Raw.Events.ready valid sig width

run_cmd do
  checkNativeProofAxioms ``typed
  checkNativeProofAxioms ``reflect
  checkNativeProofAxioms ``emitted
  checkNativeProofAxioms ``observed

end NativeProof.Frames.Vector.Readback
