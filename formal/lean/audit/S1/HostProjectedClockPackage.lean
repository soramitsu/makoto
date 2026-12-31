import HostProjectedClockInert
import HostTypedMain

/-! Every total function in a certified package keeps its contract,
    clock replay and owner partition through the projected engine. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Projection
open Schema HostLive HostReserve
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {a : HostBox.Request obs} {out : Output obs} {log : Result Raw.Window obs}
    {codes : Codes Raw.Full.Value} {seed : Seed} {bs : List UInt8}
    {oracle : HostBox.Oracle} {s : HostBox.Memory obs} {op : StmtKind}
    {n : Nat} {q : Raw.Config C}

open Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

variable {ids : List Nat} {drivers : Coverage.Drivers} {fid : Nat}
    {code : Raw.Block} {args : List Raw.Full.Value}

def Scheduled (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (f : Func) (out : Output obs) : Prop :=
  Projected.entry bs a = .success out ∧ Played p a out ∧ a.next ≤ out.memory.next ∧
    (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
    ∃ store issued, Calls.prepare p f a.args = some store ∧
      (HostBox.start a f store).stock = issued ++ out.memory.stock ∧
      BoxOracle.grants a.oracle out.memory.next = BoxOracle.grants a.oracle a.next + issued.length ∧
      (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
        (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued)

theorem scheduled (same : ∀ q, Raw.Represents bs q ↔ q = p) (idx : p.fns[a.fid]? = some f)
    (ok : Projected.entry bs a = .success out) : Scheduled bs p a f out := by
  obtain ⟨q,g,_,store,read,loc,_,ready,_,moves,unique,issued,partition⟩ := Projected.fromBytes ok
  cases (same q).mp (Raw.represents read)
  cases idx.symm.trans loc
  refine ⟨ok,played ?_,moves,unique,store,issued,ready,partition⟩
  simpa only [Projected.entry,read] using ok

theorem total [m : Meaning] (correct : Clock.Package.Correct bs p ids drivers)
    (eqs : Goal.Follows p m) (idx : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (fin : f.mayDiverge = false) (next : Nat) (input : Calls.Oracle) :
    ∃ depth steps, ∀ b : Raw.Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ (obs : Machine.Obs) w fuel, threshold b ≤ fuel → ∀ oracle (tape : Machine.Tape obs),
        let req := actual ⟨fid,args,b,fuel,next,w,input⟩ oracle tape
        ∃ out, Scheduled bs p req f out ∧ Promises p f args out.memory.host.calls.live.store out.value := by
  obtain ⟨d,s,done⟩ := ((correct.2.2 m eqs).2 next fid f code idx body args good pre input).2 fin
  refine ⟨d,s,?_⟩
  intro b dep time obs w fuel room oracle tape
  obtain ⟨out,_,entry,post,_⟩ := done b dep time obs w fuel room oracle tape
  exact ⟨out,scheduled correct.1 idx (Projected.earlier entry),post⟩

theorem atMain (proof : Clock.Package.Main bs p ids drivers fid)
    (idx : p.fns[fid]? = some f) (fin : f.mayDiverge = false)
    (next : Nat) (input : Calls.Oracle) :
    ∃ depth steps, ∀ b : Raw.Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ (obs : Machine.Obs) w fuel, threshold b ≤ fuel → ∀ oracle (tape : Machine.Tape obs),
        let req := actual ⟨fid,[],b,fuel,next,w,input⟩ oracle tape
        ∃ out, Scheduled bs p req f out ∧ Clock.Package.CompletedMain bs p req f out := by
  obtain ⟨correct,_,g,_,found,_,_,_,all⟩ := proof
  cases idx.symm.trans found
  obtain ⟨d,s,done⟩ := (all next input).2 fin
  refine ⟨d,s,?_⟩
  intro b dep time obs w fuel room oracle tape
  obtain ⟨out,_,ready⟩ := done b dep time obs w fuel room oracle tape
  exact ⟨out,scheduled correct.1 idx (Projected.earlier ready.2.1),ready⟩

#print axioms scheduled
#print axioms total
#print axioms atMain
end Makoto.S1.Cooperative.Network.Typed.Clock.Projection
