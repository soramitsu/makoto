import DataRankedWorkspace

/-! The Workspace equations force all totals at nonnegative
    indices. Negative arguments can lead to distinct total models.
    Parameterize the interpretation by a byte at minus one, allowed
    to depend on the sequence. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Workspace
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def rule : Chain.Rule Row Int where
  base := base
  advance := put
  combine := step
  allowed y := 0 ≤ y ∧ y < 256
  inverse _ k y := plus y k
  fixed := by
    intro s k
    have neg : ¬ 0 ≤ Int.negSucc k := by omega
    simp [put,replace,neg]
  closed := by
    intro s k y _
    unfold plus
    exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  right := by
    intro s k y bound
    have neg : ¬ 0 ≤ Int.negSucc k := by omega
    simp [step,get,nth,neg,plus] at *
    omega

variable {p : Program} {M N : Meaning} {t : Total}

def Equations (M : Meaning) : Prop :=
  Addition M ∧ (∀ vs, @Meaning.value M 1 vs = applyTotal (total M) vs) ∧
    ∀ i vs, i < 2 → (@Meaning.truth M i vs ↔ (@Meaning.value M i vs).yes)

theorem equations (ok : WorkspaceModel.recognized p = true) :
    Follows p M ↔ Equations M := by
  have two : ∃ f g, p.specFns = [f,g] := by
    unfold WorkspaceModel.recognized at ok
    split at ok <;> try contradiction
    exact ⟨_,_,by assumption⟩
  obtain ⟨f,g,both⟩ := two
  have a : p.specFns[0]? = some f := by simp [both]
  have b : p.specFns[1]? = some g := by simp [both]
  constructor
  · intro eq
    have add : Addition M := fun vs => (eq _ _ vs a).1.trans (first ok a vs)
    refine ⟨add,fun vs => (eq _ _ vs b).1.trans (second ok b add vs),?_⟩
    intro i vs inRange
    have n : i < p.specFns.length := by simpa [both] using inRange
    obtain ⟨val,truth⟩ := eq _ _ vs (List.getElem?_eq_getElem n)
    rw [val]
    exact truth
  · rintro ⟨add,sum,truth⟩ i fn vs found
    have n : i < 2 := by simpa [both] using (List.getElem?_eq_some_iff.mp found).choose
    have val : @Meaning.value M i vs = @mean M p (.given fn vs) fn.body := by
      match i with
      | 0 => exact (add vs).trans (first ok found vs).symm
      | 1 => exact (sum vs).trans (second ok found add vs).symm
      | _+2 => omega
    exact ⟨val,(truth i vs n).trans (iff_of_eq (congrArg Image.yes val))⟩

theorem index (t : Total) (xs : Row) (i : Int) :
    applyTotal t (args xs i) =
      .int (if i = 0 then base xs else step xs i (t (put xs i) (i-1))) := by
  simp [applyTotal,args,arg,Image.int,Image.num]

theorem determined (solved : Chain.Solves rule t) (xs : Row) (i : Int) :
    applyTotal t (args xs i) = .int (t xs i) := by
  rw [index]
  split
  · subst i; rw [solved.1]; rfl
  · rename_i nz
    exact congrArg Image.int (solved.2 xs i nz).symm

theorem recurrence (eq : Equations M) : Chain.Solves rule (total M) := by
  refine ⟨fun xs => ?_,fun xs i nz => ?_⟩
  · change (@Meaning.value M 1 (args xs 0)).num = base xs
    rw [eq.2.1,index,if_pos rfl]
    rfl
  · change (@Meaning.value M 1 (args xs i)).num = _
    rw [eq.2.1,index,if_neg nz]
    rfl

noncomputable def interpret (t : Total) : Nat → List Image → Image
  | 0,vs => plusFn vs
  | 1,vs => applyTotal t vs
  | _,_ => .unit

@[reducible] noncomputable def model (t : Total) : Meaning :=
  ⟨interpret t,fun i vs => (interpret t i vs).yes⟩

theorem reads (solved : Chain.Solves rule t) : total (model t) = t := by
  funext xs i
  change (applyTotal t (args xs i)).num = _
  rw [determined solved]
  rfl

theorem extendsSolution (ok : WorkspaceModel.recognized p = true) (solved : Chain.Solves rule t) :
    Follows p (model t) := by
  apply (equations ok).mpr
  rw [Equations,reads solved]
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => Iff.rfl⟩

theorem family (ok : WorkspaceModel.recognized p = true) (seed : Row → Int)
    (allowed : ∀ xs, 0 ≤ seed xs ∧ seed xs < 256) :
    ∃ m, Follows p m ∧ ∀ xs, @Meaning.value m 1 (args xs (-1)) = .int (seed xs) := by
  have solution := Chain.solves rule seed allowed
  refine ⟨_,extendsSolution ok solution,fun xs => ?_⟩
  exact determined solution xs (-1)

theorem distinct (ok : WorkspaceModel.recognized p = true) :
    ∃ m n, Follows p m ∧ Follows p n ∧
      ∀ xs, @Meaning.value m 1 (args xs (-1)) ≠ @Meaning.value n 1 (args xs (-1)) := by
  obtain ⟨m,a,x⟩ := family ok (fun _ => 0) (by simp)
  obtain ⟨n,b,y⟩ := family ok (fun _ => 1) (by simp)
  exact ⟨m,n,a,b,fun xs => by simp [x,y,Image.int]⟩

theorem domain (ok : WorkspaceModel.recognized p = true)
    (a : Follows p M) (b : Follows p N) (xs : Row) (i : Int) (lo : 0 ≤ i) :
    @Meaning.value M 1 (args xs i) = @Meaning.value N 1 (args xs i) ∧
    (@Meaning.truth M 1 (args xs i) ↔ @Meaning.truth N 1 (args xs i)) := by
  have left := (equations ok).mp a
  have right := (equations ok).mp b
  have same := Chain.agree (recurrence left) (recurrence right) xs i lo
  rw [left.2.2 1 _ (by decide),right.2.2 1 _ (by decide),
    left.2.1,right.2.1,determined (recurrence left),determined (recurrence right),same]
  exact ⟨rfl,Iff.rfl⟩

#print axioms equations
#print axioms recurrence
#print axioms extendsSolution
#print axioms family
#print axioms distinct
#print axioms domain
end Makoto.S1.Raw.Full.Goal.Ranked.Workspace
