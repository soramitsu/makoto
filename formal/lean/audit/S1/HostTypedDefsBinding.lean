import HostTypedDefs
import HostTypedBindingsPair
import DataErasedCompoundOfuda

/-! Bind both Windows release ledgers to a supplied prelude file and the
    definitions regenerated from decoded Core. The prelude is a byte input.
    This does not identify the running tool or establish the meaning of
    arbitrary Lean source, the individual goal labels or any signature. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Definitions
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
open NativeProof EvidenceReplay CoreVC.Native

theorem empty {p : Schema.Program} (types : p.types = []) (fns : p.specFns = []) :
    render p = some Raw.Full.Goal.Erased.Interleaved.Table.Compound.Release.definitions := by
  unfold render
  rw [types,fns]
  rfl

/-- Use directly after paired source replay with the same program and
    ledgers. No need to reparse certificates or scheduler logs. -/
def bound (p : Schema.Program) (preludeBytes : Bytes) (x y : Files.Ledger) : Bool :=
  match render p with
  | none => false
  | some data => decide (SHA256.tagged "prelude" preludeBytes = some x.prelude ∧
      SHA256.tagged "definitions" data = some x.definitions ∧
      x.prelude = y.prelude ∧ x.definitions = y.definitions)

structure Bound (p : Schema.Program) (preludeBytes : Bytes) (x y : Files.Ledger) : Prop where
  left : SHA256.tagged "prelude" preludeBytes = some x.prelude
  right : SHA256.tagged "prelude" preludeBytes = some y.prelude
  generated : ∃ data, render p = some data ∧ Complete p data ∧
    SHA256.tagged "definitions" data = some x.definitions ∧
    SHA256.tagged "definitions" data = some y.definitions

variable {p : Schema.Program} {preludeBytes bs xf yf : Bytes} {x y : Files.Ledger}

theorem checked (ok : bound p preludeBytes x y = true) : Bound p preludeBytes x y := by
  unfold bound at ok
  split at ok
  · contradiction
  · rename_i data printed
    obtain ⟨a,b,left,right⟩ := of_decide_eq_true ok
    exact ⟨a,left ▸ a,data,printed,complete printed,b,right ▸ b⟩

/-- A small paired input reader, useful independently of any scheduled
    replay. For evidence and base checks combine with Files.check. -/
def check (bs preludeBytes xf yf : Bytes) : Option (Schema.Program × Files.Ledger × Files.Ledger) := do
  let p ← Raw.decodeAll bs
  let x ← Files.decode xf
  let y ← Files.decode yf
  guard (Ofuda.paired x.header y.header)
  guard (SHA256.tagged "core" bs = some x.core ∧ x.core = y.core)
  guard (bound p preludeBytes x y)
  return (p,x,y)

theorem checkedInputs (ok : check bs preludeBytes xf yf = some (p,x,y)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ u, Files.Represents xf u ↔ u = x) ∧ (∀ v, Files.Represents yf v ↔ v = y) ∧
    Ofuda.paired x.header y.header = true ∧
    SHA256.tagged "core" bs = some x.core ∧ SHA256.tagged "core" bs = some y.core ∧
    Bound p preludeBytes x y := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,a,_,b,_,paired,_,⟨core,same⟩,_,pass,rfl,rfl,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,(Files.unique a).1,(Files.unique b).1,paired,core,same ▸ core,checked pass⟩

theorem pair {xs ys : List Bytes} (read : Raw.decodeAll bs = some p)
    (files : Files.check bs xf xs yf ys = some (x,y))
    (pass : bound p preludeBytes x y = true) :
    check bs preludeBytes xf yf = some (p,x,y) := by
  obtain ⟨a,b,paired,same,_⟩ := Files.checked files
  simp [check,read,a.decode,b.decode,paired,a.core,same,pass]
  rfl

#print axioms empty
#print axioms checked
#print axioms checkedInputs
#print axioms pair
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Definitions
