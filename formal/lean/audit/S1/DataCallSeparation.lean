import DataGoalPlace
import DataCallPlaces

/-! The three Ukehi disjointness propositions over the symbolic caller.
    In particular, two ranges may be disjoint even if one lies strictly
    inside the other, when that inner range is empty. -/
namespace Makoto.S1.Raw.Full.Calls.Separation
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

def index (f : Func) (σ : Sym) (i : Nat) : Option Term := do
  let d ← f.locals[i]?
  let .Int .Usize := d.ty | none
  σ.at i

def formula (f : Func) (σ : Sym) : Claim → Option Term
  | .differ i j => return .bin .ne (← index f σ i) (← index f σ j)
  | .outside i lo hi => do
    let x ← index f σ i
    return .bin .or (.bin .lt x (← index f σ lo)) (.bin .le (← index f σ hi) x)
  | .between lo hi lo' hi' => do
    let a ← index f σ lo
    let b ← index f σ hi
    let c ← index f σ lo'
    let d ← index f σ hi'
    return .bin .or (.bin .eq a b)
      (.bin .or (.bin .eq c d) (.bin .or (.bin .le b c) (.bin .le d a)))

/-- Generate all the claims, in argument-pair order. Fail closed on a
    prefix overlap, a non-usize index or a missing symbolic value. -/
def generate (f : Func) (σ : Sym) (args : List Arg) : Option (List Term) := do
  guard (settled args)
  (duties args).mapM (formula f σ)

variable [Meaning] {p : Program} {f : Func} {σ : Sym} {s : Store} {ρ : Valuation}
  {ℓ : Nat → Nat} {t : Term} {i : Nat}

/-- The general symbolic relation permits a hole to agree with any
    term. Require an actual slot for the current index values. -/
def Initialized (f : Func) (σ : Sym) (s : Store) : Prop :=
  ∀ i t, index f σ i = some t → s.locals[i]? ≠ some empty

theorem reads (h : Goal.Holds p f ℓ ρ σ s) (init : Initialized f σ s) (ok : index f σ i = some t) :
    ∃ n : Nat, s.nat i = some n ∧ t.val p ρ = .int n := by
  have ready := init i t ok
  simp only [index,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,decl,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i ty
  obtain ⟨d',v,decl',slot,_,seen⟩ := h.sim i t ok
  rw [decl] at decl'
  cases decl'
  have has := slotHas h.shape slot decl
  rw [ty] at has
  cases has with
  | gap => exact False.elim (ready slot)
  | number bounds =>
    simp only [Data.inRange,Data.signed,Data.bits,Bool.false_eq_true,if_false,decide_eq_true_eq] at bounds
    have got : ∃ n, s.nat i = some n := by simp [Store.nat,slot,bounds.1,guard]
    obtain ⟨n,read⟩ := got
    exact ⟨n,read,indexed' h.sim Below.refl ok read⟩

theorem iffHolds {c : Claim} (h : Goal.Holds p f ℓ ρ σ s) (init : Initialized f σ s) (ok : formula f σ c = some t) :
    t.holds p ρ ↔ c.Holds s := by
  cases c <;> simp only [formula,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  case differ =>
    obtain ⟨_,l,_,r,rfl⟩ := ok
    obtain ⟨_,a,x⟩ := reads h init l
    obtain ⟨_,b,y⟩ := reads h init r
    simp [Claim.Holds,a,b,x,y,Image.int] <;> omega
  case outside =>
    obtain ⟨_,u,_,v,_,w,rfl⟩ := ok
    obtain ⟨_,a,x⟩ := reads h init u
    obtain ⟨_,b,y⟩ := reads h init v
    obtain ⟨_,c,z⟩ := reads h init w
    simp [Claim.Holds,a,b,c,x,y,z]
  case between =>
    obtain ⟨_,u,_,v,_,w,_,r,rfl⟩ := ok
    obtain ⟨_,a,x⟩ := reads h init u
    obtain ⟨_,b,y⟩ := reads h init v
    obtain ⟨_,c,z⟩ := reads h init w
    obtain ⟨_,d,q⟩ := reads h init r
    simp [Claim.Holds,a,b,c,d,x,y,z,q,Image.int,Image.num]
    constructor
    · rintro _ _ _ _ _ rfl rfl rfl rfl
      omega
    · intro h
      specialize h _ _ _ _ rfl rfl rfl rfl
      omega

theorem exactRows {args : List Arg} {ts : List Term}
    (h : Goal.Holds p f ℓ ρ σ s) (init : Initialized f σ s) (made : generate f σ args = some ts) :
    (∀ t ∈ ts, t.holds p ρ) ↔ Disjoint s args := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
  obtain ⟨_,_,made⟩ := made
  unfold Disjoint
  generalize duties args = cs at made ⊢
  induction cs generalizing ts with
  | nil => simp at made; simp [made]
  | cons c cs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at made
    obtain ⟨_,ok,_,tail,rfl⟩ := made
    simp only [List.forall_mem_cons,iffHolds h init ok,ih tail]

#print axioms exactRows
end Makoto.S1.Raw.Full.Calls.Separation
