import HostTaskDescent

/-! Only a worker launch needs credit for a second live task. Other
    transfers can stay in a recursive component if the clock advances.
    This check is separate from the strict acyclicity test. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}

def weight (k : Kind) : Nat := if k = .spawn then 1 else 0

def heights (p : Schema.Program) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let prev := heights p n
    p.fns.map fun f => (edges f).foldl
      (fun m d => max m (index prev d.target + weight d.kind)) 0

def tier (p : Schema.Program) := index (heights p p.fns.length)

def fits (p : Schema.Program) (h : Nat → Nat) :=
  p.fns.zipIdx.all fun pair =>
    (edges pair.1).all fun d => decide (h d.target + weight d.kind ≤ h pair.2)

def stratified (p : Schema.Program) :=
  declarations p && permissions p && fits p (tier p)

structure Suitable (p : Schema.Program) (h : Nat → Nat) : Prop where
  along : ∀ {i j}, Chain p i j → h j ≤ h i
  grant : ∀ {i f site j}, p.fns[i]? = some f → Link.mk .spawn site j ∈ edges f → h j < h i

theorem strict (ok : review p = .accepted) : Suitable p (level p) :=
  ⟨fun path => Nat.le_of_lt (path.checked ok).1,fun slot link => lower ok slot link⟩

variable {h : Nat → Nat}

theorem costed (ok : fits p h = true) (atF : p.fns[i]? = some f)
    (hit : edge ∈ edges f) : h edge.target + weight edge.kind ≤ h i := by
  have all := List.all_eq_true.mp ok (f,i) (by simpa using List.mem_zipIdx_iff_getElem?.mpr atF)
  exact of_decide_eq_true (List.all_eq_true.mp all edge hit)

theorem suitable (ok : fits p h = true) : Suitable p h := by
  constructor
  · intro i j path
    induction path with
    | single atF link => exact Nat.le_trans (Nat.le_add_right _ _) (costed ok atF link)
    | join _ _ first rest => exact Nat.le_trans rest first
  · intro i f site j atF link
    exact costed ok atF link

theorem noLaunchCycle (ok : Suitable p h) {site : Nat}
    (slot : p.fns[i]? = some f) (hit : Link.mk .spawn site j ∈ edges f) :
    i ≠ j ∧ ¬ Chain p j i := by
  have lt := ok.grant slot hit
  constructor
  · rintro rfl; exact Nat.lt_irrefl _ lt
  · intro back; exact Nat.not_le.mpr lt (ok.along back)

theorem accepted (ok : stratified p = true) :
    declarations p = true ∧ permissions p = true ∧ Suitable p (tier p) := by
  simp only [stratified,Bool.and_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,suitable ok.2⟩

#print axioms strict
#print axioms costed
#print axioms suitable
#print axioms noLaunchCycle
#print axioms accepted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
