import FrameReceiptExecution
import FrameRawEventWords

/-! Source-order paths characterize every external invocation on the
    compared trace. Argument widths and the clock bound need not be
    assumed. An arbitrary initial heap suffices, and all heaps yield
    the same statement count. -/

namespace Makoto.S1.ScalarHost.Intake
open NativeProof RuntimeRefinement HostMatrixSource EvidenceReplay EvidenceSource
open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
open Frames.Raw.Pinned Frames.Observed Frames.Storage.Memory Frames.Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def Accepted (i : Invocation) (ticks : Nat) : Prop :=
  ∃ init iters h s, Path Frames.Raw.Events.primitive actualTyped iters
    (initial init typed8 (Frames.params i.cells i.weights i.columns))
    ⟨h,.returned ticks (.flag true) s⟩

def Callback (i : Invocation) (r : Observation) : Prop :=
  r = ⟨i.cells,i.weights,i.columns,r.ticks,true⟩ ∧ Accepted i r.ticks

variable {route : Route} {prelude : Bytes} {x : Package}
    {os : List Record} {rs : List Observation} {i : Invocation} {r : Observation}
    {t u : Nat} {is : List Invocation}

theorem generated (ok : compare route prelude x os = some ()) (mem : i ∈ os.flatMap Record.calls) :
    Frames.Admission.Generated i.cells i.weights i.columns := by
  obtain ⟨qs,_,same⟩ := complete ok
  have sent : i.dispatch ∈ qs.map issued := by
    rw [same]
    exact List.mem_map_of_mem mem
  obtain ⟨q,_,ready⟩ := List.mem_map.mp sent
  exact ⟨_,_,ready⟩

theorem budget (made : Frames.Admission.Generated i.cells i.weights i.columns) :
    Accepted i t ↔ Frames.Raw.verdict actualTyped Frames.Cursor.budget
      (Frames.Storage.start typed8 (Frames.params i.cells i.weights i.columns)) = some (t,true) := by
  constructor
  · rintro ⟨init,iters,h,s,path⟩
    have done := (Frames.Raw.Events.generated init table checkedTypes8 abi8 made).mpr
      ⟨iters,Nat.le_refl _,h,s,path⟩
    obtain ⟨finals,ran⟩ := (Frames.Raw.generate table checkedTypes8 abi8 made).mp done
    exact (Frames.Raw.generate table checkedTypes8 abi8 made).mpr ⟨finals,Frames.Cursor.fixed ran⟩
  · intro ok
    let init : Heap := ⟨fun _ => .flag false,fun _ => .flag false⟩
    obtain ⟨iters,_,h,s,path⟩ := (Frames.Raw.Events.generated init table checkedTypes8 abi8 made).mp ok
    exact ⟨init,iters,h,s,path⟩

theorem uniqueTicks (ok : compare route prelude x os = some ()) (mem : i ∈ os.flatMap Record.calls)
    (earlier : Accepted i t) (later : Accepted i u) : t = u :=
  congrArg Prod.fst (Option.some.inj (((budget (generated ok mem)).mp earlier).symm.trans
    ((budget (generated ok mem)).mp later)))

theorem anyHeap (ok : compare route prelude x os = some ()) (mem : i ∈ os.flatMap Record.calls)
    (ran : Accepted i t) (init : Heap) :
    ∃ iters ≤ Frames.Cursor.budget, ∃ h s, Path Frames.Raw.Events.primitive actualTyped iters
      (initial init typed8 (Frames.params i.cells i.weights i.columns))
      ⟨h,.returned t (.flag true) s⟩ :=
  (Frames.Raw.Events.generated init table checkedTypes8 abi8 (generated ok mem)).mp
    ((budget (generated ok mem)).mp ran)

theorem callback (made : Frames.Admission.Generated i.cells i.weights i.columns) :
    invoke i.dispatch = some r ↔ Callback i r := by
  constructor
  · intro done
    simp only [Invocation.dispatch,invoke,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at done
    obtain ⟨⟨ticks,answer⟩,ran,_,guarded,rfl⟩ := done
    have accepted : answer = true := by simpa [guard] using guarded
    subst answer
    exact ⟨rfl,(budget made).mpr ran⟩
  · rintro ⟨same,accepted⟩
    simp only [Invocation.dispatch,invoke,(budget made).mp accepted,guard,
      if_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    exact congrArg some same.symm

private theorem orderedCallbacks
    (all : ∀ i ∈ is, Frames.Admission.Generated i.cells i.weights i.columns) :
    (is.map Invocation.dispatch).mapM invoke = some rs ↔ Each Callback is rs := by
  induction is generalizing rs with
  | nil =>
    constructor
    · intro ok
      cases Option.some.inj ok
      exact .nil
    · rintro ⟨⟩
      rfl
  | cons i is ih =>
    have first := all i List.mem_cons_self
    have more := fun j mem => all j (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨_,ok,_,done,rfl⟩
      exact .cons ((callback first).mp ok) ((ih more).mp done)
    · intro seen
      cases seen with
      | cons ok done => exact ⟨_,(callback first).mpr ok,_,(ih more).mpr done,rfl⟩

theorem sourcePaths :
    replay route prelude x os = some rs ↔
    compare route prelude x os = some () ∧ Each Callback (os.flatMap Record.calls) rs := by
  constructor
  · intro ok
    have checked := (original ok).1
    simp only [replay,checked,arguments,Option.bind_eq_bind,Option.bind_some] at ok
    exact ⟨checked,(orderedCallbacks (fun _ mem => generated checked mem)).mp ok⟩
  · rintro ⟨checked,paths⟩
    simp only [replay,checked,arguments,Option.bind_eq_bind,Option.bind_some]
    exact (orderedCallbacks (fun _ mem => generated checked mem)).mpr paths

private theorem existsCallbacks : (∃ rs, Each Callback is rs) ↔ ∀ i ∈ is, ∃ t, Accepted i t := by
  induction is with
  | nil => exact ⟨fun _ => by simp,fun _ => ⟨[],.nil⟩⟩
  | cons i is ih =>
    constructor
    · rintro ⟨rs,all⟩ j mem
      cases all with
      | cons first rest =>
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨_,first.2⟩
        exact ih.mp ⟨_,rest⟩ _ tail
    · intro paths
      obtain ⟨t,first⟩ := paths i List.mem_cons_self
      obtain ⟨rs,rest⟩ := ih.mpr fun j mem => paths j (List.mem_cons_of_mem _ mem)
      exact ⟨⟨i.cells,i.weights,i.columns,t,true⟩::rs,.cons ⟨rfl,first⟩ rest⟩

def Returns (os : List Record) : Prop :=
  ∀ i ∈ os.flatMap Record.calls, ∃ t, Accepted i t

theorem sourceRelease (ok : compare route prelude x os = some ()) :
    (∃ rs, replay route prelude x os = some rs) ↔ Returns os := by
  constructor
  · rintro ⟨_,ran⟩
    exact existsCallbacks.mp ⟨_,(sourcePaths.mp ran).2⟩
  · intro returns
    obtain ⟨rs,all⟩ := existsCallbacks.mpr returns
    exact ⟨rs,sourcePaths.mpr ⟨ok,all⟩⟩

/-- The host is needed only at callbacks in the compared trace. No
    separate bound, typing invariant, fuel, counter or host model is
    required from the submitter of an accepting execution. -/
theorem submitted {host : RuntimeRefinement.Calls}
    (ok : compare route prelude x os = some ()) (accepted : Released route host prelude x) :
    (∃ rs, Execution.run route prelude x = some rs) ↔
    ∀ i ∈ os.flatMap Record.calls, Returned host i → ∃ t, Accepted i t := by
  rw [← equivalent ok,sourceRelease ok]
  exact ⟨fun all i mem _ => all i mem,
    fun all i mem => all i mem ((observedHost ok).mp accepted i mem)⟩

theorem pathCorrect (ok : compare route prelude x os = some ()) (returns : Returns os) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p → route.correct p := by
  obtain ⟨_,ran⟩ := (sourceRelease ok).mpr returns
  exact correct ran

run_cmd do
  checkNativeProofAxioms ``budget
  checkNativeProofAxioms ``uniqueTicks
  checkNativeProofAxioms ``anyHeap
  checkNativeProofAxioms ``sourcePaths
  checkNativeProofAxioms ``sourceRelease
  checkNativeProofAxioms ``submitted
  checkNativeProofAxioms ``pathCorrect

end Makoto.S1.ScalarHost.Intake
