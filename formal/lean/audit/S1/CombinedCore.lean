import CombinedSurface

/-! Every non-builtin row, including unused procedures, has the stated
    interface. All its returns and all its finite observations have
    witnesses tied to the same initial words and contract rows. -/
namespace Makoto.S1.Linear.Combined
open Bridge
open OpenBoxes (program)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def Answer (ds : Linear.Table) (i : Nat) (raw : Schema.Func) (r : Routine) (xs : List Int)
    (out : State) (v : Int) (g : Prop) :=
  g ∧ Reply raw xs out v ∧ ∃ owners,
    CompleteTrace ds i r (initial xs) out v g owners ∧ ∀ j, owners j = none

def Every (p : Schema.Program) (ds : Linear.Table) :=
  ∀ i raw, 5 ≤ i → p.fns[i]? = some raw → ∃ r,
    ds[i]? = some (.routine r) ∧ procedure p i raw = some r ∧ Interface raw r ∧
    (∀ c : Mutable.OpenLoans.Site, c.step ∈ r.fn.steps → Original (Agreement.mask r) raw c) ∧
    ∀ xs, Domain raw xs →
      Terminates (program ds) (Mutable.block i r.fn) (initial xs) ∧
      (∃ t v g, Answer ds i raw r xs t v g) ∧
      ∀ t x g, Run (program ds) (Mutable.block i r.fn) (initial xs) t x g →
        g ∧ ((∃ v, x = .ret v ∧ Answer ds i raw r xs t v g) ∨
          (x = .cut ∧ ∃ u v h,
            Observation.Fills (program ds) (Mutable.block i r.fn) (initial xs) t g u (.ret v) h ∧
            Answer ds i raw r xs u v h))

theorem Verified.every {p : Schema.Program} {ds : Linear.Table} (verified : Verified p ds) :
    Every p ds := by
  intro id raw user found
  obtain ⟨r,atFn,read,shape⟩ := row verified.accepted.rows user found
  obtain ⟨_,actual,_,_,sites⟩ := verified.source id r atFn
  cases Option.some.inj (actual.symm.trans found)
  refine ⟨r,atFn,read,shape,sites,?_⟩
  intro xs domain
  have adm := shape.domain.mpr domain
  have checked := verified.procedures id r (initial xs) atFn adm
  obtain ⟨t,v,g,m,ran⟩ := checked.existsReturn
  obtain ⟨holds,post,_,clean⟩ := checked.post t v g m ran
  refine ⟨checked.previous.verified.terminates,
    ⟨t,v,g,holds,shape.reply post,m,ran,clean⟩,?_⟩
  intro out x h body
  have safe := verified.correct.safe id (initial xs)
  rw [OpenBoxes.lookup atFn] at safe
  obtain ⟨yes,stop⟩ := safe adm out x h body
  refine ⟨yes,?_⟩
  rcases stop with rfl | ⟨w,rfl,answer⟩
  · obtain ⟨_,u,w,j,owners,link,trace,truth,promise,empty⟩ :=
      verified.prefixes id r _ atFn adm out h body
    exact .inr ⟨rfl,u,w,j,link,truth,shape.reply promise,owners,trace,empty⟩
  · obtain ⟨owners,trace⟩ := (checked.exactReturn out w h).mp body
    have empty := (checked.post out w h owners trace).2.2.2
    exact .inl ⟨w,rfl,yes,shape.reply answer,owners,trace,empty⟩

#print axioms Verified.every
end Makoto.S1.Linear.Combined

namespace Makoto.S1.CoreVC.Native.Combined.General
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- The supported interpretation is determined by Core alone. Both
    branches include a real entry, per-declaration results and finite
    prefix completion in addition to checked evidence. -/
def AllDeclarations (p : Schema.Program) (n : Nat) (k : OpenLoans.Model)
    (prelude : List UInt8) (pkg : Published.Package) :=
  if scalar p then
    OpenCore.Ledger (.general n) k prelude pkg p ∧ OpenCore.Main p ∧ OpenCore.Every p ∧
    ∀ xs, Safe (OpenCore.translate p xs)
  else
    ∃ ds, OpenLoans.Ledger k prelude pkg (ds.map Linear.erase) ∧
      Mutable.OpenLoans.Main p (ds.map Linear.erase) ∧ Linear.Combined.Every p ds ∧
      Safe (Linear.OpenBoxes.program ds) ∧ Mutable.OpenLoans.Nested (ds.map Linear.erase)

theorem declarations {n : Nat} {k : OpenLoans.Model} {prelude : List UInt8}
    {pkg : Published.Package} (ok : check n k prelude pkg = true) :
    (∃ p, OpenLoans.Decoded pkg p) ∧ ∀ p, OpenLoans.Decoded pkg p →
      AllDeclarations p n k prelude pkg := by
  obtain ⟨witness,all⟩ := sound ok
  refine ⟨witness,?_⟩
  intro p read
  have proof := all p read
  unfold Guarantees at proof
  unfold AllDeclarations
  split <;> rename_i mode
  · rw [if_pos mode] at proof
    exact ⟨proof.1,proof.2.1.entry,proof.2.1.procedures,proof.2.2⟩
  · rw [if_neg mode] at proof
    obtain ⟨ds,record,good,safe,_⟩ := proof
    exact ⟨ds,record,good.main,good.every,safe,good.nested⟩

#print axioms declarations
end Makoto.S1.CoreVC.Native.Combined.General
