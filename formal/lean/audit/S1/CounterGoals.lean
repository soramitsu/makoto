import CounterGoalLoops

/-! Derive the ordered list from the complete checked function table.
    This layer has no Ofuda, observer inventory, or witness argument. -/
namespace Makoto.S1.Counter.Goals
open NativeProof Windows CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def functionGoals (p : Schema.Program) (fuel i : Nat) : Option (List Goal) := do
  let f ← p.fns[i]?
  let d := Fn.mk p f
  let body ← f.body
  let s ← enter d
  if i = 9 then countGoals d fuel s body
  else return (← straight d s body).1

def ordinal (g : Goal) :=
  decide g.binders.Nodup && g.prepared ==
    (Evidence.Input.field ⟨g.name,g.kind,g.statement,g.selector,0,[]⟩)

def generate (p : Schema.Program) (fuel : Nat) : Option (List Goal) := do
  let _ ← Read.check fuel p
  let groups ← ((List.range p.fns.length).drop 5).mapM (functionGoals p fuel)
  let rows := groups.flatten
  guard (!rows.isEmpty && rows.all ordinal && decide (rows.map Goal.name).Nodup)
  return rows

def read (fuel : Nat) (raw : List UInt8) : Option (List Goal) := do
  let tree ← Verify.parse 256 raw
  let p ← Schema.decode tree
  guard (CoreBytes.encode 256 tree = some (Verify.packBytes raw))
  generate p fuel

def Derived (p : Schema.Program) (fuel : Nat) (gs : List Goal) :=
  ∃ h groups, Checked p fuel h ∧
    ((List.range p.fns.length).drop 5).mapM (functionGoals p fuel) = some groups ∧
    groups.flatten = gs ∧ gs ≠ [] ∧ gs.all ordinal = true ∧ (gs.map Goal.name).Nodup

theorem derived {p : Schema.Program} {fuel : Nat} {gs : List Goal}
    (ok : generate p fuel = some gs) : Derived p fuel gs := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨h,seen,groups,created,_,pass,rfl⟩ := ok
  refine ⟨h,groups,checked seen,created,rfl,?_⟩
  simp only [guard] at pass
  split at pass <;> try contradiction
  rename_i valid
  simpa [and_assoc] using valid

theorem fromBytes {raw : List UInt8} {fuel : Nat} {gs : List Goal}
    (ok : read fuel raw = some gs) :
    ∃ p, (∀ q, Projected raw q ↔ q = p) ∧ Derived p fuel gs ∧ generate p fuel = some gs := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨tree,_,p,seen,_,canon,done⟩ := ok
  have yes : Projected raw p := ⟨256,tree,by simpa [guard] using canon,seen⟩
  refine ⟨p,fun _ => ⟨fun other => CoreBytes.Projected.unique other yes,?_⟩,derived done,done⟩
  rintro rfl
  exact yes

#print axioms derived
#print axioms fromBytes
end Makoto.S1.Counter.Goals
