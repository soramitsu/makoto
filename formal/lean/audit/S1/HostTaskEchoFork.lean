import HostTaskEchoWorker

/-! The scheduler offer reaches a decoded Spawn. Its child uses the
    tag read from that instruction via the checked request. The same
    parent cursor resumes for a grant or a refusal. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}

open HostReserve.VC.Package.Echo.Parent (root)
open Mutex.Accept (Visits checkPath visited)
variable {child : Start} {dst site socket mu atom index id : Nat}
  {stmt : Stmt} {args : List EchoShared.Op}

theorem spawnTarget (eq : EchoShared.instruction stmt =
    some (.spawn site dst id socket mu atom index)) :
    ∃ terms span, stmt = ⟨.Spawn dst id terms,site,span⟩ := by
  unfold EchoShared.instruction at eq
  split at eq <;> try simp only [Option.some.injEq] at eq
  all_goals try contradiction
  case h_3 =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Prod.exists] at eq
    obtain ⟨_,_,_,_,_,_,bad⟩ := eq
    cases bad
  all_goals cases eq; exact ⟨_,_,rfl⟩

theorem visitsFork (up : Contains big b) (starts : Raw.beginAt Raw.machine p id = some child.ctrl)
    (walk : Visits p b q (args ++ [.spawn site dst id socket mu atom index]) u) :
    ∃ s, Fork p big q child (Mutex.Accept.back u) s := by
  induction args generalizing q with
  | nil =>
    cases walk with
    | @cons q _ _ cur tail step next z stack hit code _ ran rest =>
      cases rest
      obtain ⟨terms,span,rfl⟩ := spawnTarget code
      have one : Passage p b q.ctrl (Raw.step Raw.machine p b {} q.ctrl).state :=
        .one (by rw [ran];rfl)
      exact ⟨q.ctrl,.inl rfl,⟨cur,tail,dst,id,terms,site,span,next,stack,hit,starts⟩,
        fun _ => one.larger up⟩
  | cons hd rest ih =>
    cases walk with
    | cons _ _ _ _ ran rest =>
      obtain ⟨s,h⟩ := ih rest
      have one : Passage p b q.ctrl (Raw.step Raw.machine p b {} q.ctrl).state :=
        .one (by rw [ran];rfl)
      refine ⟨s,.inr ?_,h.site,h.parent⟩
      rcases h.prior with rfl|more
      · exact one.larger up
      exact (one.larger up).join more

theorem offerFork (up : Contains big root.budget)
    (ok : Relay.Entry.Socket.offer p o q = some (u,child)) :
    ∃ s, Fork p big q child (Mutex.Accept.back u) s := by
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,_,_,_,_,request,made,_,worker,sent,rfl,rfl⟩ := ok
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨f,_,_,_,_,path,src,_,n,one,_,m,two,_,_,_,a,read,rfl,rfl⟩ := made
  have tag := (HostSpawn.Decoded.prepared read).workerId
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at path
  obtain ⟨_,route,_,_,_,_,rfl⟩ := path
  have seen := (visited route).1
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,g,_,c,opened,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  rw [tag] at opened
  exact visitsFork (args := [.copy 50 31 32 12,.move 51 32 31,.copy 52 33 31 17,.move 53 34 33])
    (site := 54) (dst := 35) (socket := 27) (mu := 32) (atom := 34) (index := 21) up opened seen

#print axioms spawnTarget
#print axioms visitsFork
#print axioms offerFork
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
