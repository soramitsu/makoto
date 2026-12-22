import CoreVCWidthData

/-! The expected endpoints below are independent decimal constants.
Check their agreement with the model and the actual decoded declaration
at every integer type. Derive the results from the observed contracts. -/
namespace Makoto.S1.CoreVC.Widths
open Bridge
open Schema (IntTy)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

structure Range where
  index : Nat
  low : Int
  high : Int

def limits : IntTy → Range
  | .U8 => ⟨5,0,255⟩
  | .U16 => ⟨6,0,65535⟩
  | .U32 => ⟨7,0,4294967295⟩
  | .U64 => ⟨8,0,18446744073709551615⟩
  | .U128 => ⟨9,0,340282366920938463463374607431768211455⟩
  | .Usize => ⟨10,0,18446744073709551615⟩
  | .I8 => ⟨11,-128,127⟩
  | .I16 => ⟨12,-32768,32767⟩
  | .I32 => ⟨13,-2147483648,2147483647⟩
  | .I64 => ⟨14,-9223372036854775808,9223372036854775807⟩
  | .I128 => ⟨15,-170141183460469231731687303715884105728,
                170141183460469231731687303715884105727⟩

theorem bounds (k : IntTy) :
    lo k = (limits k).low ∧ hi k = (limits k).high ∧ (limits k).low ≤ (limits k).high := by
  cases k <;> decide +kernel

def identityPost : List Expr → Bool
  | [.bin .eq .result (.localVar 0)] => true
  | _ => false

private theorem post_shape {qs : List Expr} (h : identityPost qs = true) :
    qs = [.bin .eq .result (.localVar 0)] := by
  unfold identityPost at h
  split at h
  · rfl
  · contradiction

def test (k : IntTy) : Bool :=
  let i := (limits k).index
  match prog.fns[i]? with
  | none => false
  | some f =>
    5 ≤ i && !(prog.entry == some i) && f.params.length == 1 && slot f 0 == some (.num k) &&
    (body f).any (fun b => b.ret == .num k && b.pre.isEmpty && identityPost b.post)

private def types : List IntTy :=
  [.U8,.U16,.U32,.U64,.U128,.Usize,.I8,.I16,.I32,.I64,.I128]

theorem declarations (k : IntTy) : test k = true := by
  have all : types.all test = true := by decide +kernel
  have mem : k ∈ types := by cases k <;> decide +kernel
  exact List.all_eq_true.mp all k mem

private theorem frame {f : Schema.Func} {ty : IntTy} {x : Int}
    (first : slot f 0 = some (.num ty)) :
    Frame f (initial [x]) ↔ (Scalar.num ty).fits x := by
  constructor
  · intro h
    obtain ⟨k,slotEq,fit⟩ := h 0 x rfl
    cases Option.some.inj (first.symm.trans slotEq)
    exact fit
  · intro fit i v read
    cases i with
    | zero => cases read; exact ⟨_,first,fit⟩
    | succ => simp [initial] at read

private theorem apply_proc {f : Schema.Func} {b : Body} {i : Nat}
    (atFn : prog.fns[i]? = some f) (pn : 5 ≤ i) (privateFn : (prog.entry == some i) = false)
    (present : body f = some b) :
    ∀ args, Admitted f b args → ∃ s v, ∀ m, 64 ≤ m → Returns f b args m s v := by
  have ok := (checked prog projected).2 i f atFn
  simp only [if_neg (Nat.not_lt.mpr pn),privateFn,Bool.false_eq_true,if_false] at ok
  obtain ⟨other,read,verified⟩ := ok.2
  cases Option.some.inj (read.symm.trans present)
  exact verified

def Identity (k : IntTy) (f : Schema.Func) (b : Body) : Prop :=
  prog.fns[(limits k).index]? = some f ∧ body f = some b ∧ b.ret = .num k ∧
  (∀ x, Admitted f b [x] ↔ (limits k).low ≤ x ∧ x ≤ (limits k).high) ∧
  (∀ x, Admitted f b [x] → ∃ s, ∀ m, 64 ≤ m → Returns f b [x] m s x)

/-- Quantifies over the entire declared domain, including 128-bit values.
The equivalence excludes every out-of-range integer. -/
theorem all_inputs (k : IntTy) : ∃ f b, Identity k f b := by
  have seen := declarations k
  unfold test at seen
  cases atFn : prog.fns[(limits k).index]? with
  | none => simp [atFn] at seen
  | some f =>
    cases read : body f with
    | none => simp [atFn,read] at seen
    | some b =>
      simp only [atFn,read,Option.any_some,Bool.and_eq_true,Bool.not_eq_true',
        beq_iff_eq,decide_eq_true_eq,List.isEmpty_iff] at seen
      obtain ⟨⟨⟨⟨pn,nonEntry⟩,arity⟩,first⟩,⟨ret,pre⟩,post⟩ := seen
      have run := apply_proc atFn pn nonEntry read
      refine ⟨f,b,atFn,read,ret,?_,?_⟩
      · intro x
        simp [Admitted,arity,pre,TrueAt,frame first,Scalar.fits,
          (bounds k).1,(bounds k).2.1]
      · intro x adm
        obtain ⟨s,v,all⟩ := run [x] adm
        obtain ⟨_,_,_,truth,_,same⟩ := all 64 (Nat.le_refl _)
        have start := same 0 (by rw [arity]; decide)
        rw [post_shape post] at truth
        simp [TrueAt,eval,compute,start,initial] at truth
        subst v
        exact ⟨s,all⟩

theorem extremes (k : IntTy) :
    ∃ f b low high, Identity k f b ∧
      (∀ m, 64 ≤ m → Returns f b [(limits k).low] m low (limits k).low) ∧
      (∀ m, 64 ≤ m → Returns f b [(limits k).high] m high (limits k).high) ∧
      ¬ Admitted f b [(limits k).low-1] ∧ ¬ Admitted f b [(limits k).high+1] := by
  obtain ⟨f,b,ok⟩ := all_inputs k
  obtain ⟨_,_,_,adm,exec⟩ := ok
  have le := (bounds k).2.2
  obtain ⟨low,l⟩ := exec _ ((adm _).mpr ⟨Int.le_refl _,le⟩)
  obtain ⟨high,h⟩ := exec _ ((adm _).mpr ⟨le,Int.le_refl _⟩)
  exact ⟨f,b,low,high,⟨by assumption,by assumption,by assumption,adm,exec⟩,l,h,
    by rw [adm]; omega,by rw [adm]; omega⟩

def negate : Schema.Func := (prog.fns[16]?).get (by core_refl)
def negBody : Body := (body negate).get (by core_refl)

theorem neg_domain (x : Int) : Admitted negate negBody [x] ↔ -127 ≤ x ∧ x ≤ 127 := by
  have first : slot negate 0 = some (.num .I8) := by core_refl
  have pre : negBody.pre = [.bin .gt (.localVar 0) (.lit (-128))] := by core_refl
  have arity : negate.params.length = 1 := by core_refl
  simp [Admitted,arity,frame first,pre,TrueAt,eval,compute,initial,Scalar.fits,
    (bounds .I8).1,(bounds .I8).2.1,limits]
  omega

theorem negated (x : Int) (h : -127 ≤ x ∧ x ≤ 127) :
    ∃ s, ∀ m, 64 ≤ m → Returns negate negBody [x] m s (-x) := by
  obtain ⟨s,v,all⟩ := apply_proc (i := 16) (by core_refl) (by decide)
    (by core_refl) (by core_refl) [x] ((neg_domain x).mpr h)
  obtain ⟨_,_,_,truth,_,same⟩ := all 64 (Nat.le_refl _)
  have arity : negate.params.length = 1 := by core_refl
  have start := same 0 (by rw [arity]; decide)
  rw [show negBody.post = [.bin .eq .result (.bin .sub (.lit 0) (.localVar 0))]
    by core_refl] at truth
  simp [TrueAt,eval,compute,start,initial] at truth
  subst v
  exact ⟨s,all⟩

theorem minimum :
    (Scalar.num .I8).fits (-128) ∧ ¬ Admitted negate negBody [-128] ∧
    execute negate 64 negBody.stmts (initial [-128]) = none :=
  ⟨by decide,by rw [neg_domain]; decide,by core_refl⟩

#print axioms all_inputs
#print axioms extremes
#print axioms negated
#print axioms minimum
end Makoto.S1.CoreVC.Widths
