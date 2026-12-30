import HostTypedLexGuard

/-! The global order compares the declaration group, then a tuple
    of independent unbounded measures, then the phase in the group.
    Width is finite and determined from the submitted table. A call
    may change its arity, parameter positions, and all coordinates
    after the first strict drop. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Rule where
  group : Nat
  positions : List Nat
  phase : Nat
  deriving Inhabited

abbrev Scheme := List Rule

def rule (u : Scheme) (i : Nat) := u[i]?.getD ⟨0,[],0⟩

def width (u : Scheme) := u.foldr (fun r n => max r.positions.length n) 0

abbrev Tuple := List Nat × Nat

def next (x : Tuple) : Tuple := (x.1.tail,x.2)

def Smaller : Nat → Tuple → Tuple → Prop
  | 0,w,v => w.2 < v.2
  | n+1,w,v => w.1.headD 0 < v.1.headD 0 ∨
      (w.1.headD 0 = v.1.headD 0 ∧ Smaller n (next w) (next v))

theorem ranked (n : Nat) : WellFounded (Smaller n) := by
  induction n with
  | zero => exact InvImage.wf Prod.snd Nat.lt_wfRel.wf
  | succ n ih =>
    let tail : WellFoundedRelation Tuple := ⟨Smaller n,ih⟩
    let pair := fun x : Tuple => (x.1.headD 0,next x)
    apply Subrelation.wf _ (InvImage.wf pair (Prod.lex Nat.lt_wfRel tail).wf)
    intro w v drop
    exact Prod.lex_def.mpr drop

def counts (v : View) (ks : List Nat) := ks.map fun k => size (v.cur k)

def measure (p : Schema.Program) (u : Scheme) (c : Call) : Nat × Tuple :=
  let r := rule u c.1
  let ns := match p.specFns[c.1]? with
    | some g => counts (.given g c.2) r.positions
    | none => []
  (r.group,ns,r.phase)

def Less (p : Schema.Program) (u : Scheme) (a b : Call) :=
  a.1 < p.specFns.length ∧
    Prod.Lex Nat.lt (Smaller (width u)) (measure p u a) (measure p u b)

theorem order (p : Schema.Program) (u : Scheme) : WellFounded (Less p u) := by
  let tuple : WellFoundedRelation Tuple := ⟨Smaller (width u),ranked _⟩
  exact Subrelation.wf (fun h => h.2)
    (InvImage.wf (measure p u) (Prod.lex Nat.lt_wfRel tuple).wf)

theorem fits (u : Scheme) (i : Nat) : (rule u i).positions.length ≤ width u := by
  induction u generalizing i with
  | nil => simp [rule,width]
  | cons r rs ih =>
    cases i with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (ih j) (Nat.le_max_right _ _)

#print axioms ranked
#print axioms order
#print axioms fits
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
