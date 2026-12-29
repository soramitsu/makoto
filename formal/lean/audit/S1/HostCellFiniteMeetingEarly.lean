import HostCellFiniteMeetingService

/-! Tie the finite paths back to the released Core. The task that loads
    zero may park before the worker's handoff, after the handoff, after
    the increment or after the notification. The source release is
    available exactly at the unique terminal meeting state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Raw.Full.Goal hiding present
open Joint (present)
open Park (codes)
open Park.Recheck (limit)

variable {now : Nat} {cancel timeout : Int} {m m' : Cooperative.Meta Raw.Full.Value}
    {phase : Phase} {outs : Cooperative.Codes Raw.Full.Value}

open Joined (Path Finishes)
variable {d : Table} {n : Nat}

open Park.Recheck (polledAgain)

def Settles (p : Schema.Program) (f : Func) (name : Nat → Nat) (u v q : Start)
    (last : Ctrl) (t : Table) (n : Nat) (d : Table) : Prop :=
  ∀ now cancel timeout,
    let move := Step p f limit now (codes cancel timeout)
    let goal := result p limit t u
    let next := present (polledAgain p t v) q
    ∀ k x, Path move (start d u) k x →
      k ≤ n ∧ (∃ l, l + k ≤ n ∧ Path move x l goal) ∧
      ((∀ y, ¬move x y) ↔ x = goal) ∧
      (∀ out, release p f name x = some out ↔ x = goal ∧
        out = (Joint.vacant limit p name next q,last,number 0 .U8))

theorem composed (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last))
    (job : Park.Worker p f s g w t)
    (wake : ∀ now cancel timeout, Park.Delivery p limit u w now cancel timeout)
    (done : Joint.Finished p limit f name (present (polledAgain p t v) q) q last)
    (path : Path (Advances p f u) d n t) :
    Settles p f name u v q last t (2+n+1) d := by
  intro now cancel timeout move goal next k x run
  have site := (Park.Recheck.fromBytes ok).2.parkSite
  have all := (overlap path job site (wake now cancel timeout)).2
  obtain ⟨len,rest⟩ := Joined.residual all run
  obtain ⟨⟨l,tail⟩,stop⟩ := Joined.terminal rest
  have room := (Joined.residual rest tail).1
  refine ⟨len,⟨l,by omega,tail⟩,stop,?_⟩
  intro out
  have success := exactResult ok job done
  constructor
  · intro got
    have eq : x = goal := stop.mp (quiescent got)
    rw [eq] at got
    exact ⟨eq,Option.some.inj (got.symm.trans success)⟩
  · rintro ⟨eq,rfl⟩
    rw [eq]
    exact success

theorem extract (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last)) :
    serviceCheck bs = some (p,s,z,child) ∧ Park.declaration p = true ∧ hole u 48 = true := by
  simp only [Park.Recheck.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,f,s,z,child,g,read,_,guarded,a,u,_,_,tag,v,q,_,_,_,_,_,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  simp only [Bool.and_eq_true] at tag
  refine ⟨?_,tag.1.2,tag.2⟩
  simp only [Detach.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq] at read
  obtain ⟨p,s,z,child,start,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    rfl,rfl,rfl,rfl,rfl,rfl⟩ := read
  simp only [serviceCheck,start,Option.bind_eq_bind,Option.bind_some,guarded,guard,if_true,pure]

theorem scheduled (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last))
    (ne : name 1 ≠ name 2) :
    let r := loaded p s z child g
    (∀ y, Raw.Represents bs y ↔ y = p) ∧ Park.Recheck.Completed p f s z child g u v q last ∧
    Tasks.Reachable (full p f) (.running s.firstPool) (.running r) ∧
    ∃ w worker t, Park.Worker p f s g worker t ∧
      Path (Advances p f u) r 2 t ∧
      Joint.Finished p limit f name (present (polledAgain p t v) q) q last ∧
      Settles p f name u v q last t 5 r ∧
      Settles p f name u v q last t 4 (r.resume 2 14 w) ∧
      Settles p f name u v q last t 3 t := by
  intro r
  obtain ⟨unique,done⟩ := Park.Recheck.fromBytes ok
  obtain ⟨job,tag,free⟩ := extract ok
  obtain ⟨_,_,w,decl,body,mem,h⟩ := serviceFromBytes job
  have selected := Park.concrete done.parent h
  obtain ⟨a,cut⟩ := done.poll
  obtain ⟨reach,both,second⟩ := route (u := u) done.parent h
  have wake := Park.complete cut tag free (by decide : 129 ≤ limit.steps) selected.target
  have old := Park.cleared done.parent h ne
  let t := Park.counted p s z child g w body mem
  have endAt : Joint.Finished p limit f name (present (polledAgain p t v) q) q last := by
    rw [Joint.compared old]
    exact Joint.finished (Joint.reframe old ne done.compared.frame) ne done.exit (Joint.retrySteps ok)
  exact ⟨unique,done,reach,w,_,t,selected,both,endAt,composed ok selected wake endAt both,
    composed ok selected wake endAt second,composed ok selected wake endAt .here⟩

#print axioms composed
#print axioms extract
#print axioms scheduled

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
