import ValidatorBridgeStandaloneBytes
import HostRegistryExact

/-! A separate control check for every executable spawn and lock
    target. It tracks saved stacks even for bodies excluded from
    the direct data checker. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
open Schema Raw Raw.Full Interprocedural HostLive
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

open Cooperative.Network

def Audit.control (a : Audit) (depth : Nat) : Option Nat := do
  let fid ← a.program.entry
  guard (Registry.checks a.program depth && Registry.defined a.program fid)
  return fid

variable {a : Audit} {bs : List UInt8} {fuel depth fid : Nat} {whole : Bool}

theorem controlChecked (ok : inspect bs fuel whole = some a)
    (out : a.control depth = some fid) :
    a.program.entry = some fid ∧ Registry.check bs depth fid = some a.program := by
  simp only [Audit.control,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq] at out
  obtain ⟨_,entry,_,checked,rfl⟩ := out
  have read := (Standalone.source ok).1
  exact ⟨entry,by simp [Registry.check,read,(Bool.and_eq_true_iff.mp checked).1,
    (Bool.and_eq_true_iff.mp checked).2,guard]⟩

theorem tracked (ok : inspect bs fuel whole = some a)
    (out : a.control depth = some fid) {C V : Type} [DecidableEq V] (cur : Cursor C)
    (b : Budget) (codes : Cooperative.Codes V) (seed : Cooperative.Seed)
    (xs : List (Cooperative.Network.Answer V)) :
    let z := Cooperative.Network.run cur a.program b codes
      (Cooperative.Network.initial cur a.program fid seed) xs
    z.pool.stop = .live →
      Registry.Ready cur a.program z ∧
      (∀ i, (z.stack i).isSome ↔ Registry.Pending (Registry.full z.pool) i) ∧
      ∀ t ∈ Registry.full z.pool, t.status.result ≠ none → z.stack t.status.id = none :=
  Registry.registry (controlChecked ok out).2 seed xs

theorem first (ok : inspect bs fuel whole = some a)
    (pass : (a.beginAt fid [] ⟨0,1⟩).isSome = true) :
    ∃ x, ∀ b : Budget, 0 < b.depth → a.beginAt fid [] b = some x ∧
      ∀ input, SafeAt a.program x.fn b x.control (Calls.boot x.fn fid x.store b input) a.scope := by
  obtain ⟨x,start⟩ := Option.isSome_iff_exists.mp pass
  refine ⟨x,?_⟩
  intro b depth
  have done : a.beginAt fid [] b = some x := by
    simpa [Audit.beginAt,depth] using start
  exact ⟨done,(through ok done).2.2.2⟩

#print axioms controlChecked
#print axioms tracked
#print axioms first
end Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
