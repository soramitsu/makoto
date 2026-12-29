import HostCellRelayPublished

/-! Copying the two shared handles, constructing the closure and
    dispatching the spawn do not consume the next parent reply. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor Constructor.Entry
open Constructor.Entry.Transcript (agrees unused later)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {q t : Start} {rs : Race.Tape} {xs : List Nat}
variable {s : Mutex.Chain} {header launch z child w : Start} {o : Heap.Oracle}
    {tape : Race.Tape}

open Worker.Joint.Single (cells)

theorem operations {ops : List EchoShared.Op}
    (path : Mutex.Accept.route p b q ops = some t) (rs : Race.Tape) :
    Mutex.Accept.route p b (later q rs) ops = some (later t rs) := by
  induction ops generalizing q with
  | nil => cases path; rfl
  | cons op ops ih =>
    rw [Mutex.Accept.route] at path ⊢
    obtain ⟨ctrl,did,more⟩ := Option.bind_eq_some_iff.mp path
    exact Option.bind_eq_some_iff.mpr ⟨ctrl,did,ih more⟩

theorem copied (path : checkPath p q = some z) (rs : Race.Tape) :
    checkPath p (later q rs) = some (later z rs) := by
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at path ⊢
  obtain ⟨_,walk,_,ticks,_,free,rfl⟩ := path
  exact ⟨_,operations walk rs,(),ticks,(),free,rfl⟩

theorem request {a : HostSpawn.Request} (ok : Mutex.Accept.prepare p o q = some (z,a)) (rs : Race.Tape) :
    Mutex.Accept.prepare p o (later q rs) = some (later z rs,a) := by
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok ⊢
  obtain ⟨f,fn,_,space,_,path,src,parent,n,one,mu,m,two,atom,_,idx,_,child,rfl,rfl⟩ := ok
  exact ⟨f,fn,(),space,_,copied path rs,src,parent,n,one,mu,m,two,atom,(),idx,_,child,rfl,rfl⟩

theorem spawn {u : EchoParent.Cells} {x y : Int}
    (made : Child.spawn p b z u x y = some child) (rs : Race.Tape) :
    Child.spawn p b (later z rs) u x y = some (later child rs) := by
  simp only [Child.spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at made ⊢
  obtain ⟨_,room,c,beginAt,_,shape,rfl⟩ := made
  exact ⟨(),room,c,beginAt,(),shape,rfl⟩

theorem built {a : HostSpawn.Request} (made : materialize p z a = some child)
    (rs : Race.Tape) : materialize p (later z rs) a = some (later child rs) := by
  unfold materialize at made ⊢
  repeat' first | split at made <;> try contradiction
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at made
    obtain ⟨_,args,hit⟩ := made
    simp_all only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded]
    exact ⟨(),trivial,spawn hit rs⟩

theorem locate (actual : locateAt p o launch = some (z,child)) (rs : Race.Tape) :
    locateAt p o (later launch rs) = some (later z rs,later child rs) := by
  simp only [locateAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at actual ⊢
  obtain ⟨_,ok,_,a,prepared,_,made,rfl,rfl⟩ := actual
  exact ⟨(),ok,_,a,request prepared rs,_,built made rs,rfl,rfl⟩

#print axioms operations
#print axioms copied
#print axioms request
#print axioms spawn
#print axioms built
#print axioms locate
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
