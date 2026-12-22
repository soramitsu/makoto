import FlowTerms
import audit.NativeProof.MixedReceipt

/-! Transport the S1 binder-indexed scalar semantics to the native checker's
raw, ID-indexed source semantics. A witness is a derivation built out of the
constructors below. It can be supplied by an untrusted observer. -/
namespace Makoto.S1.CoreVC.Native
open Bridge NativeProof RawGround
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Bindings := List (String × Carrier)

structure Context where
  bs : Bindings
  ds : List MixedDeclarations.Decl
  init : (MixedDeclarations.initialize ds 0).isSome = true
  types : ds.map Prod.snd =
    bs.map (fun p => if p.2 = .int then BinderRead.Kind.int else .bool)

def assignAt (c : Context) (ρ : Bridge.Env) (i : Nat) : BinderRead.Source Unit :=
  if (c.ds[i]?).map Prod.snd = some .bool then .boolean (decide (ρ i = 1)) else .num (ρ i)

theorem typed (c : Context) (ρ : Bridge.Env) : MixedDeclarations.Typed c.ds (assignAt c ρ) := by
  intro i id k found _
  have h := congrArg (fun xs : List BinderRead.Kind => xs[i]?) c.types
  simp only [List.getElem?_map,found,Option.map_some] at h
  cases atPos : c.bs[i]? with
  | none => simp [atPos] at h
  | some pair =>
    obtain ⟨name,t⟩ := pair
    cases t <;> simp [atPos] at h <;> subst k <;> simp [assignAt,found,BinderRead.kind]

private theorem bool_fit (bs : Bindings) (ρ : Bridge.Env) (start i : Nat)
    (fit : FitsAt ρ start bs) (isBool : (bs[i]?).map Prod.snd = some .bool) :
    ρ (start + i) = 0 ∨ ρ (start + i) = 1 := by
  induction bs generalizing start i with
  | nil => simp at isBool
  | cons b bs ih =>
    obtain ⟨_,k⟩ := b
    cases k <;> cases i <;> simp only [FitsAt,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,
        Nat.add_zero,Option.some.injEq] at fit isBool ⊢
    · contradiction
    · simpa [Nat.add_assoc,Nat.add_comm 1] using ih (start+1) _ fit isBool
    · exact fit.1
    · simpa [Nat.add_assoc,Nat.add_comm 1] using ih (start+1) _ fit.2 isBool

private theorem lookup (c : Context) (ρ : Bridge.Env) {i id : Nat} {k : BinderRead.Kind}
    (found : c.ds[i]? = some (id,k)) :
    MixedGoal.sourceEnv c.ds (assignAt c ρ) id =
      some (if k = .bool then V.b (decide (ρ i = 1)) else .z (ρ i)) := by
  obtain ⟨table,ok⟩ := Option.isSome_iff_exists.mp c.init
  rw [MixedGoal.sourceEnv_initialized _ _ _ ok]
  have hit := (MixedDeclarations.position ok).2 found
  by_cases bit : k = .bool <;> simp [MixedScalarRaw.environment,hit,assignAt,found,bit]

inductive Tag where | number | bit | formula
abbrev Tag.data : Tag → Type | .number => Int | .bit | .formula => Bool
def codeBit (b : Bool) : Int := if b then 1 else 0
def Tag.code : (k : Tag) → k.data → Int
  | .number, x => x
  | .bit, b | .formula, b => codeBit b
def Tag.value : (k : Tag) → k.data → V
  | .number, x => .z x
  | .bit, b => .b b
  | .formula, b => .p b

/-- Distinguish Boolean data from propositions even though their S1 codes agree. -/
def Aligned (c : Context) (d : Nat) (k : Tag) (t : Bridge.Term) (u : Raw) : Prop :=
  ∀ ρ, Fits c.bs ρ → ∃ a : k.data, t.val ρ = k.code a ∧
    DirectFormula.original d u (MixedGoal.sourceEnv c.ds (assignAt c ρ)) = some (k.value a)

namespace Aligned
variable {c : Context} {d : Nat} {x y : Bridge.Term} {a b : Raw} {i id : Nat}

theorem number (found : c.ds[i]? = some (id,.int)) :
    Aligned c (d+1) .number (.var i) (.var id) := by
  intro ρ _
  refine ⟨ρ i,rfl,?_⟩
  simp [DirectFormula.original,walk,lookup c ρ found,fromOption,evaluator,Tag.value]

theorem bit (found : c.ds[i]? = some (id,.bool)) :
    Aligned c (d+1) .bit (.var i) (.var id) := by
  intro ρ fit
  have h := congrArg (fun xs : List BinderRead.Kind => xs[i]?) c.types
  simp only [List.getElem?_map,found,Option.map_some] at h
  have pos : (c.bs[i]?).map Prod.snd = some .bool := by
    cases atPos : c.bs[i]? with
    | none => simp [atPos] at h
    | some pair =>
      obtain ⟨_,k⟩ := pair
      cases k <;> simp_all
  refine ⟨decide (ρ i = 1),?_,?_⟩
  · have cases' := bool_fit c.bs ρ 0 i fit pos
    rw [Nat.zero_add] at cases'
    rcases cases' with h | h <;> simp [Bridge.Term.val,Tag.code,codeBit,h]
  · simp [DirectFormula.original,walk,lookup c ρ found,fromOption,evaluator,Tag.value]

theorem int (n : Int) (bound : -(2^127) ≤ n ∧ n < 2^127) :
    Aligned c (d+1) .number (.int n) (.int n) := by
  intro ρ _
  exact ⟨n,rfl,by simp only [DirectFormula.original,walk,if_pos bound]; rfl⟩

theorem bool (v : Bool) : Aligned c (d+1) .bit (.bool v) (.bool v) :=
  fun _ _ => ⟨v,rfl,rfl⟩

theorem truth (v : Bool) : Aligned c (d+1) .formula (.truth v) (.prop v) :=
  fun _ _ => ⟨v,rfl,rfl⟩

private def eval2 (op : Infix) (u v : V) : Option V :=
  match early op u with
  | some value => some value
  | none => combine (evaluator sourceInstruction) op u v

private theorem binary {k l : Tag} (h : Aligned c d k x a) (j : Aligned c d k y b)
    (op : Infix) (f : Bridge.Term → Bridge.Term → Bridge.Term)
    (step : ∀ (ρ : Bridge.Env) (u v : k.data), x.val ρ = k.code u → y.val ρ = k.code v →
      ∃ z : l.data, (f x y).val ρ = l.code z ∧ eval2 op (k.value u) (k.value v) = some (l.value z)) :
    Aligned c (d+1) l (f x y) (.infixOp op a b) := by
  intro ρ fit
  obtain ⟨u,ux,ua⟩ := h ρ fit
  obtain ⟨v,vy,vb⟩ := j ρ fit
  obtain ⟨z,zxy,zab⟩ := step ρ u v ux vy
  refine ⟨z,zxy,?_⟩
  let env := MixedGoal.sourceEnv c.ds (assignAt c ρ)
  change (DirectFormula.original d a env).bind (fun s =>
    match early op s with
    | some w => some w
    | none => (DirectFormula.original d b env).bind (fun t =>
        combine (evaluator sourceInstruction) op s t)) = _
  unfold env
  rw [ua,vb]
  exact zab


theorem add (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .number (.add x y) (.infixOp .add a b) := by
  apply binary h j .add .add
  intro ρ u v ux vy
  refine ⟨u + v,?_,rfl⟩
  simp [Bridge.Term.val,ux,vy,Tag.code]

theorem sub (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .number (.sub x y) (.infixOp .sub a b) := by
  apply binary h j .sub .sub
  intro ρ u v ux vy
  refine ⟨u - v,?_,rfl⟩
  simp [Bridge.Term.val,ux,vy,Tag.code]

theorem mul (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .number (.mul x y) (.infixOp .mul a b) := by
  apply binary h j .mul .mul
  intro ρ u v ux vy
  refine ⟨u * v,?_,rfl⟩
  simp [Bridge.Term.val,ux,vy,Tag.code]

theorem lt (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .formula (.lt x y) (.infixOp .lt a b) := by
  apply binary h j .lt .lt
  intro ρ u v ux vy
  refine ⟨decide (u < v),?_,rfl⟩
  simp [Bridge.Term.val,ux,vy,Tag.code,codeBit]

theorem le (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .formula (.le x y) (.infixOp .le a b) := by
  apply binary h j .le .le
  intro ρ u v ux vy
  refine ⟨decide (u ≤ v),?_,?_⟩
  · simp [Bridge.Term.val,ux,vy,Tag.code,codeBit]
  · simp [eval2,early,combine,evaluator,sourceInstruction,decode,Tag.value]
    apply Bool.eq_iff_iff.mpr
    simp

theorem gt (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .formula (.gt x y) (.infixOp .gt a b) := by
  apply binary h j .gt .gt
  intro ρ u v ux vy
  refine ⟨decide (u > v),?_,rfl⟩
  simp [Bridge.Term.val,ux,vy,Tag.code,codeBit]

theorem ge (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .formula (.ge x y) (.infixOp .ge a b) := by
  apply binary h j .ge .ge
  intro ρ u v ux vy
  refine ⟨decide (u ≥ v),?_,?_⟩
  · simp [Bridge.Term.val,ux,vy,Tag.code,codeBit]
  · simp [eval2,early,combine,evaluator,sourceInstruction,decode,Tag.value]
    apply Bool.eq_iff_iff.mpr
    simp

theorem eq (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .formula (.eq x y) (.infixOp .eq a b) := by
  apply binary h j .eq .eq
  intro ρ u v ux vy
  refine ⟨decide (u = v),?_,?_⟩
  · simp [Bridge.Term.val,ux,vy,Tag.code,codeBit]
  · simp [eval2,early,combine,evaluator,sourceInstruction,decode,Tag.value,carrier,kind]

theorem ne (h : Aligned c d .number x a) (j : Aligned c d .number y b) :
    Aligned c (d+1) .formula (.ne x y) (.infixOp .ne a b) := by
  apply binary h j .ne .ne
  intro ρ u v ux vy
  refine ⟨decide (u ≠ v),?_,?_⟩
  · simp [Bridge.Term.val,ux,vy,Tag.code,codeBit]
  · simp [eval2,early,combine,evaluator,sourceInstruction,decode,Tag.value,carrier,kind]

theorem and (h : Aligned c d .formula x a) (j : Aligned c d .formula y b) :
    Aligned c (d+1) .formula (.and x y) (.infixOp .and a b) := by
  apply binary h j .and .and
  intro ρ u v ux vy
  change Bool at u v
  cases u <;> cases v <;> first
    | exact ⟨true,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩
    | exact ⟨false,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩

theorem or (h : Aligned c d .formula x a) (j : Aligned c d .formula y b) :
    Aligned c (d+1) .formula (.or x y) (.infixOp .or a b) := by
  apply binary h j .or .or
  intro ρ u v ux vy
  change Bool at u v
  cases u <;> cases v <;> first
    | exact ⟨true,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩
    | exact ⟨false,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩

theorem imp (h : Aligned c d .formula x a) (j : Aligned c d .formula y b) :
    Aligned c (d+1) .formula (.imp x y) (.infixOp .imp a b) := by
  apply binary h j .imp .imp
  intro ρ u v ux vy
  change Bool at u v
  cases u <;> cases v <;> first
    | exact ⟨true,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩
    | exact ⟨false,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩

theorem iff (h : Aligned c d .formula x a) (j : Aligned c d .formula y b) :
    Aligned c (d+1) .formula (.iff x y) (.infixOp .iff a b) := by
  apply binary h j .iff .iff
  intro ρ u v ux vy
  change Bool at u v
  cases u <;> cases v <;> first
    | exact ⟨true,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩
    | exact ⟨false,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩

theorem eqBit (h : Aligned c d .bit x a) (j : Aligned c d .bit y b) :
    Aligned c (d+1) .formula (.eq x y) (.infixOp .eq a b) := by
  apply binary h j .eq .eq
  intro ρ u v ux vy
  change Bool at u v
  cases u <;> cases v <;> first
    | exact ⟨true,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩
    | exact ⟨false,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩

theorem neBit (h : Aligned c d .bit x a) (j : Aligned c d .bit y b) :
    Aligned c (d+1) .formula (.ne x y) (.infixOp .ne a b) := by
  apply binary h j .ne .ne
  intro ρ u v ux vy
  change Bool at u v
  cases u <;> cases v <;> first
    | exact ⟨true,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩
    | exact ⟨false,by simp [Bridge.Term.val,ux,vy,Tag.code,codeBit],rfl⟩

theorem toBit (h : Aligned c d .formula x a) :
    Aligned c (d+1) .bit (.decide x) (.app (.const "decide") [a]) := by
  intro ρ fit
  obtain ⟨u,ux,ua⟩ := h ρ fit
  refine ⟨u,?_,?_⟩
  · change Bool at u
    cases u <;> simp [Bridge.Term.val,ux,Tag.code,codeBit]
  · change ((DirectFormula.original d a _).bind (fun v => some [v])).bind
      (fun vs => (evaluator sourceInstruction).primitive .decide vs) = _
    rw [ua]
    rfl

theorem neg (h : Aligned c d .number x a) :
    Aligned c (d+1) .number (.neg x) (.unary .neg a) := by
  intro ρ fit
  obtain ⟨u,ux,ua⟩ := h ρ fit
  refine ⟨-u,by simp [Bridge.Term.val,ux,Tag.code],?_⟩
  change (DirectFormula.original d a _).bind (unary (evaluator sourceInstruction) .neg) = _
  rw [ua]
  change some (V.z (0-u)) = some (.z (-u))
  rw [Int.zero_sub]

end Aligned
end Makoto.S1.CoreVC.Native
