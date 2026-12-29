import HostCellEntryReplace

/-! The service driver always starts after six setup turns. Only the
    first denial stops earlier. The driver never looks ahead at the
    oracle in order to choose the switch time. -/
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

variable {chain : Mutex.Chain} {tape : Race.Tape} {r : Mutex.Table} {x : Choices.State}
    {m : Mutex.Machine}

open Mutex.Accept.Nested.After.Minimum

def destination (o : Heap.Oracle) : State emptyObs :=
  (if o 0 then 0 else 3,.jobs (Decision.verdict o))

theorem setup (dec : Decision.inspect bs = some (p,chain))
    (checked : Echo.check p chain = true) (verified : Prefix.verified p = true) :
    Finishes (run p f o m tape) (destination o) (Race.turns o) (6,.jobs (.running chain.firstPool)) := by
  have ready := Mutex.joined (Joined.assembled dec)
  have front := Echo.forced ready checked o m
  have old := Joined.scheduled (f := f) (tape := tape) (o := o) dec verified
  cases one : o 0 with
  | false =>
    simp only [Mutex.terminal,one,Bool.false_and,Bool.false_eq_true,ite_false] at front
    have prefixRun := fixedSetup (f := f) (tape := tape) front 3
    simp only [destination,Decision.verdict,Race.turns,one,Bool.false_and,Bool.false_eq_true,ite_false]
    refine prefixRun.finish (k := 0) (.done ?_)
    intro y go
    cases go with
    | setup step => cases step
  | true =>
    have prior : Choices.Forced (Race.system p tape o) chain.firstPool 6 (Mutex.terminal chain o) := by
      unfold Mutex.terminal
      split
      · rename_i granted
        exact (Choices.grantedSetup ready one (Bool.and_eq_true_iff.mp granted).2).1
      · rename_i no
        have denied := Choices.deniedSetup (service := Race.service p (Prefix.action p) tape)
          ready (Bool.eq_false_iff.mpr no)
        simpa only [one,ite_true] using denied
    simp only [one,ite_true] at front
    simp only [destination,one,ite_true]
    exact replaceSetup front prior old

theorem opened (dec : Decision.inspect bs = some (p,chain)) (checked : Echo.check p chain = true)
    (len : Joined.tight p 31 = true) (slot : p.fns[10]? = some f)
    (start : Raw.beginAt Raw.machine p 10 = some c) (frame : Calls.prepare p f [] = some t) :
    Opening p (original o) chain.first.before f c t ∧
    ∃ k, k ≤ 32 ∧ Fixed (run p f o m tape) k (6,origin (original o) f c t)
      (6,.jobs (.running chain.firstPool)) := by
  have ready := Mutex.joined (Joined.assembled dec)
  have found := ready.first.read
  simp only [Mutex.locate,slot,start,frame,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at found
  obtain ⟨q,hit,_,_,rfl⟩ := found
  simp only [Joined.tight,slot,start,frame,Option.any_some,Bool.and_eq_true,Option.isSome_iff_exists,
    Option.isNone_iff_eq_none] at len
  obtain ⟨⟨_,short⟩,_⟩ := len
  cases Option.some.inj ((Joined.seekMore short (by decide : 32 ≤ 64)).symm.trans hit)
  obtain ⟨g,y,u,op⟩ := open_iff.mp (handoff ready checked o)
  cases Option.some.inj (op.function.symm.trans slot)
  cases Option.some.inj (op.initial.symm.trans start)
  cases Option.some.inj (op.prepared.symm.trans frame)
  obtain ⟨k,lt,path⟩ := (Mutex.sought short o).trace
  have room : k < (original o).fuel := by change k < 64; omega
  refine ⟨op,k+1,lt,?_⟩
  exact untilSwitch op.arrived.1 room path

#print axioms setup
#print axioms opened

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
