import HostCellEntrySystem
import HostCellEntryEcho
import HostCellJoinedSchedule

/-! Use the ordinary entry rule and an explicit number of setup
    turns. When the counter reaches zero the service driver receives
    the actual task table and cell registry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open Mutex.Accept
open Mutex.Accept.Joined (Fixed Finishes)
open HostReserve.VC.Package.Echo.Parent (emptyObs root)

variable {rest after : Driver obs} {j : Nat} {u : HostBox.Memory obs} {z : Raw.Config Raw.Window}

abbrev State (obs : Machine.Obs) := Nat × Phase obs

inductive Staged (p : Schema.Program) (f : Func) (a : HostBox.Request obs)
    (rest after : Driver obs) : State obs → State obs → Prop where
  | core {j n : Nat} {z : Raw.Config Raw.Window} {u : HostBox.Memory obs} {y : Phase obs}
      (go : Step p f a rest (.core n z u) y) :
      Staged p f a rest after (j,.core n z u) (j,y)
  | setup {j : Nat} {x y : PoolState obs}
      (go : Tasks.Step (machine p a.budget a.oracle rest) x y) :
      Staged p f a rest after (j+1,.jobs x) (j,.jobs y)
  | service {x y : PoolState obs} (go : Tasks.Step after x y) :
      Staged p f a rest after (0,.jobs x) (0,.jobs y)

theorem onlyCore (w : State obs) :
    Staged p f a rest after (j,.core (n+1) c s) w ↔
      w = (j,liftHop a n (one p f a c s)) := by
  constructor
  · intro move
    cases move with
    | core go => cases go; rfl
  · rintro rfl
    exact .core .core

theorem untilSwitch (hit : Hit p f a.budget a.oracle q) (lt : k < n)
    (path : Live Raw.machine (engine obs a.oracle) p f a.budget k c s q.ctrl q.data) :
    Fixed (Staged p f a rest after) (k+1) (j,.core n c s) (j,.jobs (Tasks.initial a.fid q)) := by
  generalize hc : q.ctrl = z at path
  generalize hd : q.data = u at path
  induction path generalizing n with
  | here =>
    cases hc
    cases hd
    cases n with
    | zero => omega
    | succ n =>
      have blank : (⟨q.ctrl,q.data,fun _ => none⟩ : Node obs) = q := by
        rw [← funext hit.blank]
      obtain ⟨d,made⟩ := hit.made
      have go : one p f a q.ctrl q.data = .switchAt q := by
        simp [one,hit.time,hit.stopped,boundary,blank,made]
      refine .go onlyCore ?_
      rw [go]
      exact .here _
  | @more k c z s u d go tail ih =>
    cases n with
    | zero => omega
    | succ n =>
      subst z u
      have time := (replay hit lt (.more go tail)).1
      obtain ⟨effect,shape,status,result⟩ := go
      refine .go onlyCore ?_
      simp only [one,time,ite_true,effect,shape,status,result,Option.isNone_none,decide_true,
        Bool.and_self,liftHop]
      exact ih (n := n) (by omega) rfl rfl

#print axioms onlyCore
#print axioms untilSwitch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
