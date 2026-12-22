import DataOps

/-! Count identities across an update without inspecting the result with an
    ownership checker. One moved operand is an intermediate live owner. -/
namespace Makoto.S1.Raw.Data
open Schema
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {i : Nat} {xs : List Value} {v w root next : Value} {s t : Store} {q : Place}

theorem setCount (a : Nat) (h : xs[i]? = some v) :
    ((xs.set i w).flatMap Value.owners).count a + v.owners.count a =
      (xs.flatMap Value.owners).count a + w.owners.count a := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      cases h
      simp only [List.set_cons_zero,List.flatMap_cons,List.count_append]
      omega
    | succ i =>
      have step := ih (i := i) h
      simp only [List.set_cons_succ,List.flatMap_cons,List.count_append]
      omega

theorem patchCount {path : List Nat} (a : Nat)
    (seen : get path root = some v) (ok : patch path root w = some next) :
    next.owners.count a + v.owners.count a = root.owners.count a + w.owners.count a := by
  induction path generalizing root next with
  | nil => cases seen; cases ok; exact Nat.add_comm _ _
  | cons i is ih =>
    cases root with
    | node tag children =>
      simp only [get,Option.bind_eq_bind,Option.bind_eq_some_iff] at seen
      simp only [patch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨child,found,atChild⟩ := seen
      obtain ⟨y,other,z,changed,rfl⟩ := ok
      rw [found] at other
      cases other
      have recursed := ih atChild changed
      have written := setCount (w := z) a found
      cases tag <;> simp only [Value.owners,List.count_append] <;> omega

theorem atPlace {path : List Nat} (ok : locate s q = some (root,path,v)) :
    s.locals[q.localId]? = some root ∧ get path root = some v := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,h,_,_,_,seen,rfl,rfl,rfl⟩ := ok
  exact ⟨h,seen⟩

theorem assignCount (a : Nat) (ok : assign s q v = some t) :
    t.inventory.count a = s.inventory.count a + v.owners.count a ∧ t.retired = s.retired := by
  simp only [assign,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨owner,path,old⟩,found,_,valid,z,changed,_,_,rfl⟩ := ok
  obtain ⟨rootAt,oldAt⟩ := atPlace found
  have clean : v.live = true ∧ old.owners = [] := by simpa [guard] using valid
  have nested := patchCount a oldAt changed
  rw [clean.2,List.count_nil] at nested
  have whole := setCount (w := z) a rootAt
  refine ⟨?_,rfl⟩
  simp only [Store.inventory,Store.ids,List.count_append]
  omega

theorem dropCount (a : Nat) (ok : dropAt s q = some t) :
    t.inventory.count a = s.inventory.count a ∧ s.retired <:+ t.retired := by
  simp only [dropAt,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,⟨owner,path,old⟩,found,_,_,z,changed,_,⟨_,_,rfl⟩,rfl⟩ := ok
  obtain ⟨rootAt,oldAt⟩ := atPlace found
  have nested := patchCount a oldAt changed
  have noids : empty.owners = [] := by simp [empty,Value.owners]
  rw [noids,List.count_nil] at nested
  have whole := setCount (w := z) a rootAt
  refine ⟨?_,⟨old.owners,rfl⟩⟩
  simp only [Store.inventory,Store.ids,List.count_append]
  omega

theorem movedCount (a : Nat) (ok : readOperand s (.Move i) = some (v,t)) :
    t.inventory.count a + v.owners.count a = s.inventory.count a ∧ t.retired = s.retired := by
  obtain ⟨root,_,h,_,_,_⟩ := loaded (move ok).1
  have same : root = v := by
    have seen := (move ok).1
    simp only [load,locate,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at seen
    obtain ⟨_,⟨r,h',path,res,x,atPath,rfl⟩,_,_,rfl⟩ := seen
    rw [h] at h'
    cases h'
    cases res
    cases atPath
    rfl
  subst root
  change s.locals[i]? = some v at h
  have whole := setCount (w := empty) a h
  have noids : empty.owners = [] := by simp [empty,Value.owners]
  rw [noids,List.count_nil] at whole
  simp only [readOperand,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,⟨_,_,rfl⟩,rfl,rfl⟩ := ok
  refine ⟨?_,rfl⟩
  simp only [Store.inventory,Store.ids,List.count_append]
  omega

theorem constantClean {k : ConstVal} (ok : constant k = some v) : v.owners = [] := by
  cases k <;> try contradiction
  all_goals
    simp only [constant,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    first | obtain ⟨_,_,_,_,rfl⟩ := ok | subst v
    simp [number,unit,bit,Value.owners]

theorem operandCount {o : Operand} (a : Nat) (ok : readOperand s o = some (v,t)) :
    t.inventory.count a + v.owners.count a = s.inventory.count a ∧ t.retired = s.retired := by
  cases o with
  | Move => exact movedCount a ok
  | Copy =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨x,_,_,clean,rfl,rfl⟩ := ok
    have clear : x.owners = [] := by simpa [guard] using clean
    simp [clear]
  | Const =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨x,found,rfl,rfl⟩ := ok
    simp [constantClean found]

theorem operandsCount {os : List Operand} (a : Nat) (ok : readAll s os = some (xs,t)) :
    t.inventory.count a + (xs.flatMap Value.owners).count a = s.inventory.count a ∧
    t.retired = s.retired := by
  induction os generalizing s xs with
  | nil => cases ok; simp
  | cons o os ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨v,u⟩,first,⟨vs,r⟩,rest,rfl,rfl⟩ := ok
    dsimp only at rest
    obtain ⟨one,oneEq⟩ := operandCount a first
    obtain ⟨many,manyEq⟩ := ih rest
    dsimp only at many
    refine ⟨?_,manyEq.trans oneEq⟩
    simp only [List.flatMap_cons,List.count_append]
    omega

#print axioms dropCount
#print axioms assignCount
#print axioms operandsCount
end Makoto.S1.Raw.Data
