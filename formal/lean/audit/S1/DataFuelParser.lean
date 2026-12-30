import DataFuelItems

/-! Simultaneous induction over the reader, its array continuation
    and its object continuation. An accepted value can be replayed
    with one unit per consumed character, or any greater allowance. -/
namespace Makoto.S1.Raw.Fuel
open NativeProof.CoreJson
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open Windows.CoreBytes (encode)
variable {k : Nat} {cs rest : Tape} {v : J}

theorem atomic {c : Char}
    (short : rest.length ≤ cs.length)
    (eq : ∀ n, front n c cs = some (v,rest))
    (fixed : ∀ n, encode (n+1) v = encode 1 v) :
    rest.length < (c::cs).length ∧ ∀ n, k+1 ≤ n ∨ (c::cs).length ≤ rest.length+n →
      NativeProof.CoreJson.read n (c::cs) = some (v,rest) ∧ Stable n v := by
  rw [List.length_cons]
  refine ⟨by omega,?_⟩
  rintro (_|n) enough
  · omega
  refine ⟨by rw [readNext,eq],?_⟩
  rintro (_|m) more
  · omega
  exact (fixed n).trans (fixed m).symm

theorem identity {α : Type} (o : Option α) : o.bind (fun x => some x) = o := by
  cases o <;> rfl

theorem next (arr : Arrays k) (obj : Objects k) : Reads (k+1) := by
  intro input v rest hit
  cases input
  · simp [NativeProof.CoreJson.read] at hit
  rename_i c cs
  rw [readNext] at hit
  by_cases text : (c == '"') = true
  · simp only [front,text,Option.bind_eq_some_iff,Prod.exists,ite_true,Option.bind_eq_bind,
      Option.pure_def,Option.bind_some] at hit
    obtain ⟨s,tail,body,eq⟩ := hit
    cases Option.some.inj eq
    exact atomic (Nat.le_of_lt (quoted body)) (fun _ => by
      simp only [front,text,body,ite_true,Option.bind_eq_bind,Option.pure_def,
        Option.bind_some]) (fun _ => rfl)
  by_cases brace : (c == '{') = true
  · cases empty : literal ['}'] cs with
    | some r =>
      simp only [front,text,brace,empty,Bool.false_eq_true,ite_true,ite_false,Option.bind_eq_bind,
          Option.pure_def,Option.bind_some] at hit
      cases Option.some.inj hit
      exact atomic (spelled empty) (fun _ => by
        simp only [front,text,brace,empty,Bool.false_eq_true,ite_true,ite_false,
          Option.bind_eq_bind,Option.pure_def,Option.bind_some]) (fun _ => rfl)
    | none =>
      simp only [front,text,brace,empty,identity,Bool.false_eq_true,ite_true,ite_false,
          Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
      obtain ⟨short,again⟩ := obj hit
      rw [List.length_cons]
      refine ⟨by omega,?_⟩
      rintro (_|n) enough
      · omega
      obtain ⟨step,stable⟩ := again n (by omega)
      exact ⟨by
        rw [readNext]
        simp only [front,text,brace,empty,step,Bool.false_eq_true,ite_true,ite_false,
          Option.bind_eq_bind,Option.pure_def,Option.bind_some],stable (by simp)⟩
  by_cases openArr : (c == '[') = true
  · cases empty : literal [']'] cs with
    | some r =>
      simp only [front,text,brace,openArr,empty,Bool.false_eq_true,ite_true,ite_false,
          Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
      cases Option.some.inj hit
      exact atomic (spelled empty) (fun _ => by
        simp only [front,text,brace,openArr,empty,Bool.false_eq_true,ite_true,ite_false,
          Option.bind_eq_bind,Option.pure_def,Option.bind_some]) (fun _ => rfl)
    | none =>
      simp only [front,text,brace,openArr,empty,identity,Bool.false_eq_true,ite_true,ite_false,
          Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
      obtain ⟨short,again⟩ := arr hit
      rw [List.length_cons]
      refine ⟨by omega,?_⟩
      rintro (_|n) enough
      · omega
      obtain ⟨step,stable⟩ := again n (by omega)
      exact ⟨by
        rw [readNext]
        simp only [front,text,brace,openArr,empty,step,Bool.false_eq_true,ite_true,ite_false,
          Option.bind_eq_bind,Option.pure_def,Option.bind_some],stable (by simp)⟩
  by_cases nothing : (c == 'n') = true
  · simp only [front,text,brace,openArr,nothing,Option.bind_eq_some_iff,Bool.false_eq_true,
      ite_true,ite_false,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
    obtain ⟨r,word,eq⟩ := hit
    cases Option.some.inj eq
    exact atomic (spelled word) (fun _ => by
      simp only [front,text,brace,openArr,nothing,word,Bool.false_eq_true,ite_true,ite_false,
        Option.bind_eq_bind,Option.pure_def,Option.bind_some]) (fun _ => rfl)
  by_cases yes : (c == 't') = true
  · simp only [front,text,brace,openArr,nothing,yes,Option.bind_eq_some_iff,Bool.false_eq_true,
      ite_true,ite_false,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
    obtain ⟨r,word,eq⟩ := hit
    cases Option.some.inj eq
    exact atomic (spelled word) (fun _ => by
      simp only [front,text,brace,openArr,nothing,yes,word,Bool.false_eq_true,ite_true,ite_false,
        Option.bind_eq_bind,Option.pure_def,Option.bind_some]) (fun _ => rfl)
  by_cases no : (c == 'f') = true
  · simp only [front,text,brace,openArr,nothing,yes,no,Option.bind_eq_some_iff,Bool.false_eq_true,
      ite_true,ite_false,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
    obtain ⟨r,word,eq⟩ := hit
    cases Option.some.inj eq
    exact atomic (spelled word) (fun _ => by
      simp only [front,text,brace,openArr,nothing,yes,no,word,Bool.false_eq_true,ite_true,
        ite_false,Option.bind_eq_bind,Option.pure_def,Option.bind_some]) (fun _ => rfl)
  by_cases zero : (c == '0') = true
  · simp only [front,text,brace,openArr,nothing,yes,no,zero,Bool.false_eq_true,ite_true,ite_false,
      Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
    cases Option.some.inj hit
    exact atomic (Nat.le_refl _) (fun _ => by
      simp only [front,text,brace,openArr,nothing,yes,no,zero,Bool.false_eq_true,ite_true,
        ite_false,Option.bind_eq_bind,Option.pure_def,Option.bind_some]) (fun _ => rfl)
  have size := digits cs (c.toNat-'0'.toNat)
  cases word : decimal cs (c.toNat-'0'.toNat) with
  | mk number tail =>
    rw [word] at size
    simp only [front,text,brace,openArr,nothing,yes,no,zero,word,Option.bind_eq_some_iff,
        Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
    obtain ⟨_,test,eq⟩ := hit
    cases Option.some.inj eq
    exact atomic size (fun _ => by
      simp only [front,text,brace,openArr,nothing,yes,no,zero,word,test,Bool.false_eq_true,
        ite_false,Option.bind_eq_bind,Option.pure_def,Option.bind_some]) (fun _ => rfl)

theorem parser (k : Nat) : Reads k ∧ Arrays k ∧ Objects k := by
  induction k with
  | zero =>
    exact ⟨by intro cs v rest ok; simp [NativeProof.CoreJson.read] at ok,
      by intro cs acc v rest ok; simp [elements] at ok,
      by intro cs acc v rest ok; simp [fields] at ok⟩
  | succ k ih => exact ⟨next ih.2.1 ih.2.2,arrays ih.1 ih.2.1,objects ih.1 ih.2.2⟩

#print axioms parser
end Makoto.S1.Raw.Fuel
