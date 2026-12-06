import audit.NativeProof.ScopedEquality

namespace NativeProof.ScopedEquality.Cases

open DirectLet BinderRead BinderTrace

private def scope : Bound
  | 7 => some (8,.int)
  | 3 => some (2,.int)
  | _ => none

-- The sibling lets reuse local ID 91. Both visit declaration 8 before 2.
private def left : Expr := .letE 91 .int (.var 7) (.var 91)
private def right (same : Bool) : Expr :=
  .letE 75 .int (.var 3) (.letE 91 .int (.var (if same then 7 else 75)) (.var 91))

private def build (same : Bool) := lower scope 3 (fun _ => none) (initial 9 3) left (right same)

private def schedule (s : State) (gate : Nat) :=
  Scheduler.lower (DirectEquality.graph s.arena) (.accepted gate) [] (lengths s)
    .disabled ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ (s.width - 1) 100
    (ScopedColumns.columns s.used)

private def raw (same : Bool) : Option Branches := do
  let (s,gate) ← build same
  match schedule s gate with
  | .complete branches => some branches
  | _ => none


set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem columns_and_roots :
    (build true).map (fun (s,i) => (s.used,ScopedColumns.columns s.used,s.width,i)) =
      some ([8,2],[2,1],4,0) ∧
    (build false).map (fun (s,i) => (s.used,ScopedColumns.columns s.used,s.width,i)) =
      some ([8,2],[2,1],4,2) := by cbv

private def positive : Branches := [[Prefix.rowOf [-1,0,0]]]
private def negative : Branches :=
  [[Prefix.rowOf [-1,1,-1]], [Prefix.rowOf [0,-1,1], Prefix.rowOf [-1,-1,1]]]

theorem positive_schedule : raw true = some positive := by cbv
theorem negative_schedule : raw false = some negative := by cbv

-- The interpreter dispatches the four audited checker bodies at four
-- distinct IDs. The positive branch carries the coefficient vector (-1,0,0).
private def program : Nat → Option CoreExec.Fn
  | 0 => some Addition.compiled
  | 1 => some (Product.compiled 0)
  | 2 => some Comparison.compiled
  | 3 => some (Matrix.compiled 0 1 2)
  | _ => none

def kernel : DirectAffineGoal.Kernel :=
  ⟨program,3,0,1,2,rfl,rfl,rfl,rfl⟩

private def input : MatrixWire.Input where
  data := [1,1,0, 0,0,0, 0,0,0]
  weights := [1]
  cols := 3
  rowsPositive := by decide
  colsPositive := by decide
  fits := by decide
  shape := by decide
  dataWords := by intro n h; simp at h; omega
  weightWords := by intro n h; simp at h; omega

theorem positive_kernel : DirectAffineGoal.Accepted kernel 2 positive := by
  intro b member
  simp only [positive,List.mem_singleton] at member
  subst b
  refine ⟨input,[1],2048,rfl,rfl,?_,?_⟩
  · decide +kernel
  · decide +kernel

theorem positive_replay (rows : Branches) (done : raw true = some rows) :
    DirectAffineGoal.Accepted kernel 2 rows := by
  rw [positive_schedule] at done
  cases done
  exact positive_kernel

-- Declaration 2 is the first projected coordinate and declaration 8 is
-- second. Opposite input assignments exercise the two ordered branches.
theorem negative_counterexamples :
    Passes [1,0] [Prefix.rowOf [-1,1,-1]] ∧
    Passes [0,1] [Prefix.rowOf [0,-1,1],Prefix.rowOf [-1,-1,1]] := by
  constructor
  · intro r hr; simp only [List.mem_singleton] at hr; subst r; decide
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · decide
    · rw [List.mem_singleton] at h; subst r; decide

theorem negative_replay (k : DirectAffineGoal.Kernel) (rows : Branches)
    (done : raw false = some rows) : ¬ DirectAffineGoal.Accepted k 2 rows := by
  rw [negative_schedule] at done
  cases done
  intro accepted
  exact DirectAffineGoal.accepted_refutes k [1,0] negative accepted _ (List.mem_cons_self ..)
    negative_counterexamples.1

theorem negative_weights (b : List Row) (hb : b ∈ negative) (ws : List Nat) :
    Limbs.limbCertifies b ws 2 = false := by
  have witness : ∃ xs : List Int, xs.length = 2 ∧ Passes xs b := by
    rcases List.mem_cons.mp hb with rfl | h
    · exact ⟨[1,0],rfl,negative_counterexamples.1⟩
    · rw [List.mem_singleton] at h
      subst b
      exact ⟨[0,1],rfl,negative_counterexamples.2⟩
  obtain ⟨xs,width,holds⟩ := witness
  cases ok : Limbs.limbCertifies b ws 2 with
  | false => rfl
  | true =>
    rw [← width] at ok
    exact False.elim (certifies_sound b ws xs (Limbs.limbCertifies_sound _ _ _ ok) holds)

theorem false_source : ¬ EqualAt (α := Unit)
    (fun id => .num (if id = 3 then 1 else 0)) left (right false) := by
  simp [EqualAt,left,right,denote,kind,put]


/-- Instantiate the source theorem with the checked raw arguments. The
declarations may hold any two integers, including unequal ones. -/
theorem source_by_replay (x y : Int) :
    EqualAt (α := Unit) (fun id => .num (if id = 7 then x else y)) left (right true) := by
  let rho : Nat → Source Unit := fun p => .num (if p = 8 then x else y)
  have decl : Declarations scope 9 rho := by
    intro id p t h _
    unfold scope at h
    split at h <;> cases h <;> exact ⟨by decide,rfl⟩
  have names : ∀ id p t, scope id = some (p,t) →
      (Source.num (α := Unit) (if id = 7 then x else y)) = rho p := by
    intro id p t h
    unfold scope at h
    split at h <;> cases h <;> rfl
  have goodRun := positive_schedule
  have info := columns_and_roots.1
  cases h : build true with
  | none => simp [raw,h] at goodRun
  | some pair =>
    obtain ⟨s,i⟩ := pair
    simp only [raw,h] at goodRun
    cases hs : schedule s i with
    | complete bs =>
      simp [hs] at goodRun
      subst bs
      simp [h] at info
      exact checked scope 3 9 rho _ decl names left (right true) s i h _ _ 100 positive hs kernel
        (by rw [info.2.1]; exact positive_kernel)
    | rejected | unfinished => simp [hs] at goodRun

end NativeProof.ScopedEquality.Cases
