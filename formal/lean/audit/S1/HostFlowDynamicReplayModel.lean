import HostFlowDynamicUnified

/-! Model independence for the actual remaining rows. Empty source
    contracts permit one interpretation even for bodies promising
    termination. Preserve slice bounds, fuel, states and every
    scheduler condition in both directions. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Unified
open ValidatorBridge.Flow.Joins
open Coverage.Transcript (samePost promised)
open HostReserve.VC
variable {p : Schema.Program} {ids : List Nat} {drivers : Drivers} {M N : Meaning}
    {bs observer base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {n i next : Nat} {extra : Replay.Automatic.Extra} {claim : Array UInt8}
    {xs : List Replay.Frame}

def plain (p : Schema.Program) (ids : List Nat) :=
  ids.all fun i => p.fns[i]?.any fun f => f.requires.isEmpty && f.ensures.isEmpty

theorem finite {f : Func} {a : HostReserve.VC.Input} {obs : Machine.Obs}
    {rest : CellStep.Driver obs} (pre : f.requires = []) (out : f.ensures = [])
    (run : @Coverage.Check obs M p a f rest false) :
    @Coverage.Check obs N p a f rest false := by
  have eq := samePost (M := M) (N := N) (p := p) (input := a) out
  rcases run with basic | ⟨bad,_⟩ | ⟨order,inv,tags,goals,follows⟩
  · obtain ⟨c,t,start,witness⟩ := basic
    rw [eq] at witness
    exact Or.inl ⟨c,t,start,witness⟩
  · contradiction
  obtain ⟨reqM,⟨c,t,start,witness⟩,_,steps,rights⟩ := goals
  rw [eq] at witness
  have req : @Requires N p f a.args := ⟨reqM.2.1,fun _ mem => by simp [pre] at mem⟩
  exact Or.inr (Or.inr ⟨order,inv,tags,⟨⟨reqM.1,req⟩,⟨c,t,start,witness⟩,
    fun _ _ _ => promised out _ _ _,steps,rights⟩,follows⟩)

theorem exchange (ok : plain p ids = true) (mem : i ∈ ids)
    (row : @Row M p next drivers i) : @Row N p next drivers i := by
  intro f code hit body args legal req input
  have shape := List.all_eq_true.mp ok i mem
  simp only [hit,Option.any_some,Bool.and_eq_true,List.isEmpty_iff] at shape
  obtain ⟨pre,out⟩ := shape
  have ready : @Requires M p f args := ⟨req.1,fun _ inside => by simp [pre] at inside⟩
  obtain ⟨safe,total⟩ := row f code hit body args legal ready input
  constructor
  · intro b pos seen w fuel
    exact Coverage.Transcript.transfer pre out (safe b pos seen w fuel)
  intro must
  obtain ⟨depth,steps,finish⟩ := total must
  refine ⟨depth,steps,?_⟩
  intro b pos deep long seen w fuel room
  exact finite pre out (finish b pos deep long seen w fuel room)

theorem model (pass : verify extra bs n claim observer profile base rows = some (p,xs,ids)) :
    ∃ m, Raw.Full.Goal.Follows p m := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at pass
  obtain ⟨_,q,_,_,verified,_,_,r,ys,replayed,_,_,same,frames,_⟩ := pass
  subst r ys
  have table := Receipts.Table.checked verified
  have agree := (Replay.Automatic.source replayed).1 q |>.mp ((Raw.uniqueAt table.decoded q).mpr rfl)
  exact agree ▸ table.model

theorem oneMeaning (pass : verify extra bs n claim observer profile base rows = some (p,xs,ids))
    (ok : plain p ids = true) (m : Meaning) :
    (∀ cursor, ∀ i ∈ ids, @Row m p cursor drivers i) ↔ Complete extra bs p n xs drivers := by
  rw [← (checked pass).2.2.2.2]
  constructor
  · intro test base _ cursor i mem
    exact exchange ok mem (test cursor i mem)
  intro all cursor i mem
  obtain ⟨base,law⟩ := model pass
  exact exchange ok mem (all base law cursor i mem)

/-- Compatibility with the existing single-parent interface.
    The body and its empty contract come from the entry check. -/
theorem entry (pass : verify extra bs n claim observer profile base rows = some (p,xs,[10]))
    (shape : Coverage.Transcript.entryShape p = true) (m : Meaning) :
    @Coverage.Transcript.Parent m p drivers ↔ Complete extra bs p n xs drivers := by
  obtain ⟨f,hit,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp shape).2
  obtain ⟨_,_,pre,out,_⟩ := Coverage.Transcript.shape shape hit
  have ready : plain p [10] = true := by simp [plain,hit,pre,out]
  rw [← oneMeaning pass ready m,← Coverage.Transcript.parent shape]
  simp

#print axioms finite
#print axioms exchange
#print axioms model
#print axioms oneMeaning
#print axioms entry
end Unified
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
