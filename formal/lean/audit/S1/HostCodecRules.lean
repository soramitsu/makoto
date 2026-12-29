import HostCodecWords

/-! Recognize small sufficient sets of hypotheses in regenerated goals.
    A rule can use either a hypothesis itself or its left conjunct. -/
namespace Makoto.S1.HostReserve.VC.Package.Codec
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Premises [Meaning] (p : Schema.Program) (ρ : Valuation) (hs : List Term) : Prop :=
  ∀ h ∈ hs, h.holds p ρ

structure Rule where
  hs : List Term
  goal : Term
  proof : ∀ [m : Meaning] (p : Schema.Program) (ρ : Valuation), Follows p m →
    Specs p → Premises p ρ hs → goal.holds p ρ

def gives (a : Term) (b : Term) := decide (a = b) || match b with
  | .bin .and x _ => decide (a = x)
  | _ => false

def matchesGoal (g : Obligation) (r : Rule) :=
  decide (g.claim = r.goal) && r.hs.all fun a => g.hyps.any (gives a)

theorem useRule [m : Meaning] {p : Schema.Program} {g : Obligation} {r : Rule}
    (eqs : Follows p m) (s : Specs p) (yes : matchesGoal g r = true) : g.Valid p := by
  intro ρ _ facts
  obtain ⟨claim,checked⟩ := Bool.and_eq_true_iff.mp yes
  rw [of_decide_eq_true claim]
  apply r.proof p ρ eqs s
  intro a mem
  obtain ⟨b,inside,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked a mem)
  rcases Bool.or_eq_true_iff.mp hit with same | left
  · rw [of_decide_eq_true same]
    exact facts _ inside
  · split at left <;> try contradiction
    rw [of_decide_eq_true left]
    exact (Term.holdsAnd.mp (facts _ inside)).1

abbrev byte := Schema.Ty.Int .U8
abbrev short := Schema.Ty.Int .U16
abbrev pair := Schema.Ty.Array byte 2
abbrev v (i : Nat) (t : Schema.Ty) := Term.var (.free i t)
abbrev b (i : Nat) := v i byte
abbrev w (i : Nat) := v i short
abbrev a (i : Nat) := v i pair
abbrev ix (i : Nat) := v i (.Int .Usize)
abbrev same (x y : Term) := Term.bin .eq x y
abbrev get (x i : Term) := Term.get byte x i
abbrev enc (x : Term) := Term.app 0 (.cons x .nil)
abbrev dec (x y : Term) := Term.app 1 (.cons x (.cons y .nil))
abbrev within (t : Term) (n : Int) := Term.bin .and (.bin .le (.int 0) t) (.bin .le t (.int n))
abbrev upper (t : Term) (k : Int) := Term.bin .lt (.int k) (.len t)
abbrev index (t : Term) (k : Int) := Term.bin .and (.bin .le (.int 0) (.int k)) (upper t k)
abbrev masked := Term.word .band 16 false (w 0) (.int 255)
abbrev divided := Term.bin .div (w 0) (.int 256)
abbrev bytes := Term.node pair .list (.cons (b 2) (.cons (b 4) .nil))

def widen (t : Term) (l h : Int) (le : l ≤ h) : Rule :=
  ⟨[within t l],within t h,by
    intro _ p ρ _ _ hs
    have h := hs _ List.mem_cons_self
    simp only [within,Term.holdsAnd,Term.holdsLe,Term.valInt,Image.numInt] at h ⊢
    exact ⟨h.1,Int.le_trans h.2 le⟩⟩

def atPair (t : Term) (k : Int) (lo : 0 ≤ k) (hi : k < 2) (both : Bool) : Rule :=
  ⟨[same (.len t) (.int 2)],if both then index t k else upper t k,by
    intro _ p ρ _ _ hs
    have h := hs _ List.mem_cons_self
    simp only [same,Term.holdsEq,Term.valLen,Term.valInt] at h
    have h := congrArg Image.num h
    simp only [Image.numInt] at h
    cases both <;> simp only [Bool.false_eq_true,if_false,if_true,index,upper,Term.holdsAnd,
      Term.holdsLe,Term.holdsLt,Term.valLen,Term.valInt,Image.numInt,h] <;> first | exact hi | exact ⟨lo,hi⟩⟩

def inEncoding (k : Int) (lo : 0 ≤ k) (hi : k < 2) : Rule :=
  ⟨[],index (enc (w 0)) k,by
    intro _ p ρ eqs s _
    simp only [index,upper,enc,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valInt,
      Term.valLen,Term.valApp,Term.valCons,Term.valNil,Image.numInt,Image.childrenNode,encoded eqs s]
    exact ⟨lo,hi⟩⟩

def fitsMask : Rule :=
  ⟨[within (w 0) 65535,same (w 1) masked],within (w 1) 255,by
    intro _ p ρ _ _ hs
    simp [Premises,within,same,masked] at hs ⊢
    obtain ⟨⟨lo,hi⟩,eq⟩ := hs
    rw [eq,low lo hi]
    simp only [Image.numInt]
    omega⟩

def fitsDiv : Rule :=
  ⟨[within (w 0) 65535,same (w 3) divided],within (w 3) 255,by
    intro _ p ρ _ _ hs
    simp [Premises,within,same,divided,numeric] at hs ⊢
    rw [hs.2]
    simp only [Image.numInt]
    omega⟩

def fitsMul : Rule :=
  ⟨[within (b 5) 255,same (w 6) (b 5)],within (.bin .mul (w 6) (.int 256)) 65535,by
    intro _ p ρ _ _ hs
    simp [Premises,within,same,numeric] at hs ⊢
    rw [hs.2]
    omega⟩

end Makoto.S1.HostReserve.VC.Package.Codec
