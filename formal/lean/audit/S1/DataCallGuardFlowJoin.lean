import DataCallGuardFlowBytes

/-! Packages of residual facts and generated rows. The erased proof
    field checks a plan against its exact incoming facts and code.
    Keeping a fact at a join requires membership on both sides. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {routes : Routes} {p : Program} {fid site i j k h : Nat} {u v : Pairs} {mark : Mark}
    {positive flag : Bool} {span : Span} {l : Loop} {x : Stmt} {yes no rest block : Block}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {g : Func}

open Facts (prune)

def common (a b : Pairs) : Pairs := a.filter (fun q => decide (q ∈ b))

theorem agreed (a b : Pairs) : common a b ⊆ a ∧ common a b ⊆ b := by
  constructor
  · exact fun _ h => (List.mem_filter.mp h).1
  · exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem append [Meaning] {P Q R : List Site → Prop} {a b : List Site}
    (left : Yields p P a) (right : Yields p Q b)
    (done : ∀ sites, P sites → Q sites → R sites) : Yields p R (a ++ b) :=
  merge (l := some a) (r := some b) (fun _ h => by cases h; exact left)
    (fun _ h => by cases h; exact right) done rfl

theorem triple [Meaning] {P Q R S : List Site → Prop} {a b c : List Site}
    (left : Yields p P a) (middle : Yields p Q b) (right : Yields p R c)
    (done : ∀ sites, P sites → Q sites → R sites → S sites) :
    Yields p S (a ++ b ++ c) :=
  append (append (R := fun sites => P sites ∧ Q sites) left middle (fun _ => And.intro))
    right (fun sites pair => done sites pair.1 pair.2)

structure Plan (p : Program) (fid : Nat) (routes : Routes) (u : Pairs) (mark : Mark) (block : Block) where
  out : Pairs
  rows : List Site
  valid : ∀ [Meaning], Scan.declarations p →
    Yields p (fun sites => Code p sites fid routes u mark block out) rows

def prepend (tail : Plan p fid routes v mark rest)
    (step : ∀ sites, Code p sites fid routes v mark rest tail.out →
      Code p sites fid routes u none (x::rest) tail.out) : Plan p fid routes u none (x::rest) :=
  ⟨tail.out,tail.rows,by
    intro meaning decl
    have proof := tail.valid decl
    exact ⟨fun sites sub => step sites (proof.covers sites sub),proof.checked⟩⟩

def ordinary (basic : localOnly x.kind = true)
    (tail : Plan p fid routes (prune (touched x.kind) u) none rest) :
    Plan p fid routes u none (x::rest) :=
  prepend tail (fun _ => Code.localOp basic)

def record (left : i ≠ h) (right : j ≠ h)
    (tail : Plan p fid routes (prune (touched (compare h i j positive)) u)
      (some (i,j,h,positive)) rest) :
    Plan p fid routes u none (⟨compare h i j positive,site,span⟩::rest) :=
  prepend tail (fun _ => Code.record left right)

#print axioms agreed
#print axioms append
#print axioms triple
#print axioms Plan.valid
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
