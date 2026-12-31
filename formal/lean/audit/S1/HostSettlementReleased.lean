import HostSettlementForced

/-! Both checks read the same Core. Recover the original function and
    the constructor chain from the bytes, without a supplied identifier,
    caller table, terminal state or postcondition proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC (actual snapshot attach boot)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {bs : List UInt8} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {c : Raw.Config Raw.Window} {t : Store}
    {a : HostBox.Request obs} {o : Heap.Oracle} {rs : Machine.Tape obs} {q : Node obs}
    {rest : Driver obs} {rates : Nat → Nat} {limit : Bool} {n : Nat}
    {policy : Sweep.Policy (Node obs) Raw.Full.Value} {heap : SharedHeap.State}
    {answers : Bounded.Responses obs} {test : Raw.Full.Value → Bool}

open Coverage.Transcript.ServiceRows
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Ukehi
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {a : HostBox.Request emptyObs} {rest : Driver emptyObs} {packet : Packet}
    {profile : String} {base : List UInt8} {rows : List (List UInt8)} {chain : Mutex.Chain}

def release (bs : List UInt8) (profile : String) (base : List UInt8) (rows : List (List UInt8))
    (a : HostBox.Request emptyObs) (rest : Driver emptyObs) (n : Nat) := do
  let (p,packet,f) ← Denial.inspect bs profile base rows a rest n
  let (_,chain) ← Entry.inspect bs
  return (p,packet,f,chain)

theorem together (ok : release bs profile base rows a rest n = some (p,packet,f,chain)) :
    Denial.inspect bs profile base rows a rest n = some (p,packet,f) ∧
    Entry.inspect bs = some (p,chain) ∧ Raw.decodeAll bs = some p ∧
    p.fns[10]? = some f ∧ f.ensures = [] := by
  simp only [release,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p₀,t₀,f₀,ran,q,c₀,opened,eqp,eqt,eqf,eqc⟩ := ok
  subst p₀ t₀ f₀ c₀
  obtain ⟨reviewed,_,fid,hit,none⟩ := Denial.read ran
  have read := (Generated.Automatic.accepted.mp
    (Generated.Automatic.rechecked.mp (unpack reviewed).1).1).1
  have unique := (Entry.exercised opened).1
  have eq : p = q := (unique p).mp ((Raw.uniqueAt read p).mpr rfl)
  rw [fid] at hit
  exact ⟨ran,eq.symm ▸ opened,read,hit,none⟩

theorem denials (ok : release bs profile base rows a rest n = some (p,packet,f,chain)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    (∀ m, Raw.Full.Goal.Follows p m → ∀ cursor drivers i, i ≠ 10 →
      @Coverage.Transcript.Row m p cursor drivers i) ∧
    ∀ m : Meaning, @Result emptyObs m p a f rest false (Dispatch.read bs a) ∧
      ∀ o : Heap.Oracle, (o 0 && o 1) = false → ∀ d : Mutex.Machine,
        @Result emptyObs m p (Entry.original o) f (Constructor.Echo.choices p d) false
          (Dispatch.read bs (Entry.original o)) ∧
        ∀ k P, Tasks.Bound.finishes (Constructor.Echo.run p o d) P k (.running chain.firstPool) ↔
          turnsNeeded o ≤ k ∧ P (number 2 .U8) := by
  obtain ⟨ran,opened,dec,hit,none⟩ := together ok
  obtain ⟨unique,model,outside,atRequest⟩ := Denial.certified ran
  refine ⟨unique,model,outside,fun m => ⟨(atRequest m).1,?_⟩⟩
  letI : Meaning := m
  exact fun o stop d => ⟨original opened dec hit none stop d,deadline opened stop d⟩

#print axioms together
#print axioms denials
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
