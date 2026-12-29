import FrameVectorOriginCall

/-! Reachability from ordinary ABI values excludes data outside
    the uninitialized, owned and shared-array slot cases. Every
    caller, temporary argument and returned file is covered. -/

namespace NativeProof.Frames.Storage.Memory.Origin
open CoreExec RuntimeFrame RuntimeTrace TypeErasure Events
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def OutputOK (h : Heap) : Signal → Prop
  | .call f => FileOK h f.slots
  | _ => True

def StateOK (h : Heap) : Memory.State → Prop
  | .active _ frames => StackOK h frames
  | .returned _ _ finals => FileOK h finals

def Ready (x : World) : Prop := StateOK x.heap x.state

variable {h h' : Heap} {n : Nat} {s t : File} {sig : Signal} {stmt : TStmt}
    {k : List Cursor.Cursor} {l : Cursor.Link} {rest : List Frame} {r : Roots}
    {p : Program} {v : Value} {out : Memory.State} {eval : Evaluator}

theorem issued (source : FileOK h s) (ok : Issue eval p h s r stmt h' t sig) :
    Preserves h h' ∧ FileOK h' t ∧ OutputOK h' sig := by
  cases ok with
  | copy made | assign made =>
    obtain ⟨kept,after⟩ := assigned source made
    exact ⟨kept,after,True.intro⟩
  | computed | bounds =>
    exact ⟨unchanged,source.store (x := .val _) True.intro _,True.intro⟩
  | call _ _ made _ =>
    obtain ⟨kept,after,params⟩ := bound source made
    exact ⟨kept,after,entered _ _ params⟩
  | _ => exact ⟨unchanged,source,True.intro⟩

theorem popped (source : FileOK h s) (others : StackOK h rest)
    (ok : pop h n s l rest v = some out) : StateOK h out := by
  rcases l with ⟨count,pending⟩
  cases pending with
  | none => cases Option.some.inj ok; exact truncated source _
  | some record =>
    simp only [pop,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨caller,top,post,write,_,_,rfl⟩ := ok
    obtain ⟨stack,rfl⟩ := List.getLast?_eq_some_iff.mp top
    obtain ⟨waiting,active⟩ := appended.mp others
    rw [StateOK,List.dropLast_concat]
    exact appended.mpr ⟨waiting,(restored (truncated source _) active write).store
      (x := .val v) True.intro _⟩

theorem handled (source : FileOK h s) (others : StackOK h rest)
    (payload : OutputOK h sig) (ok : handle h n s k l rest sig = some out) :
    StateOK h out := by
  cases sig with
  | call =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact appended.mpr ⟨appended.mpr ⟨others,source⟩,payload⟩
  | ret => exact popped source others ok
  | _ => cases Option.some.inj ok; exact appended.mpr ⟨others,source⟩

theorem active : Ready (Events.active h n s k l rest) ↔ StackOK h rest ∧ FileOK h s :=
  appended

variable {x y : World}

theorem step (source : Ready x) (ok : Pass eval p x y) : Ready y := by
  cases ok with
  | instruction _ _ made installed =>
    obtain ⟨others,frame⟩ := active.mp source
    obtain ⟨kept,after,payload⟩ := issued frame made
    exact handled after (others.later kept) payload installed
  | top _ installed | again _ installed =>
    obtain ⟨others,frame⟩ := active.mp source
    exact handled frame others (by trivial) installed
  | _ => exact active.mpr (active.mp source)

theorem history (source : Ready x) (ok : Path eval p n x y) : Ready y := by
  induction ok with
  | stop => exact source
  | step go _ ih => exact ih (step source go)

theorem entry (h : Heap) (f : TypedFn) (args : List Value) :
    Ready (initial h f args) := by
  intro frame mem
  cases List.mem_singleton.mp mem
  apply entered
  intro x slot
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp slot
  exact True.intro

theorem reached {f : TypedFn} {args : List Value}
    (ok : Path eval p n (initial h f args) y) : Ready y :=
  history (entry _ _ _) ok

run_cmd do
  checkNativeProofAxioms ``issued
  checkNativeProofAxioms ``popped
  checkNativeProofAxioms ``handled
  checkNativeProofAxioms ``step
  checkNativeProofAxioms ``reached

end NativeProof.Frames.Storage.Memory.Origin
