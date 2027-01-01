import DataArithmeticBranching

/-! Maintain lower and upper bounds for exact term values.
    Intersect the current interval with each further established range. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure Band where
  lo : Int
  hi : Int

abbrev Table := List (Term × Band)

def Band.intersect (a b : Band) : Band := ⟨max a.lo b.lo,min a.hi b.hi⟩

def record (s : Table) (t : Term) (b : Band) : Table :=
  let tight := match s.lookup t with
    | some old => b.intersect old
    | none => b
  (t,tight) :: s

def encloses (a : Band) (x : Int) : Prop := a.lo ≤ x ∧ x ≤ a.hi

def Sound [Meaning] (p : Schema.Program) (ρ : Valuation) (s : Table) :=
  ∀ t b, s.lookup t = some b → encloses b (t.val p ρ).num

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Table}
    {t : Term} {b : Band}

theorem recorded (known : Sound p ρ s) (inside : encloses b (t.val p ρ).num) :
    Sound p ρ (record s t b) := by
  intro a d hit
  simp only [record,List.lookup_cons] at hit
  split at hit
  · rename_i eq
    cases beq_iff_eq.mp eq
    split at hit
    · rename_i old found
      have earlier := known _ _ found
      cases hit
      simp only [Band.intersect,encloses] at *
      omega
    cases hit
    exact inside
  exact known _ _ hit

def Band.plus (a b : Band) : Band := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Band.minus (a b : Band) : Band := ⟨a.lo-b.hi,a.hi-b.lo⟩
def Band.scale (a : Band) (k : Int) : Band :=
  if 0 ≤ k then ⟨a.lo*k,a.hi*k⟩ else ⟨a.hi*k,a.lo*k⟩

omit [Meaning] in
theorem scaled {x : Int} (known : encloses b x) (k : Int) :
    encloses (b.scale k) (x*k) := by
  unfold Band.scale
  split
  · rename_i pos
    exact ⟨Int.mul_le_mul_of_nonneg_right known.1 pos,Int.mul_le_mul_of_nonneg_right known.2 pos⟩
  rename_i neg
  have lower := Int.mul_le_mul_of_nonneg_right known.2 (show 0 ≤ -k by omega)
  have upper := Int.mul_le_mul_of_nonneg_right known.1 (show 0 ≤ -k by omega)
  simp only [Int.mul_neg] at lower upper
  simp only [encloses]
  omega

#print axioms recorded
#print axioms scaled
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
