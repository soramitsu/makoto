import HostMixedShutdownBudget

/-! Compute costs from the decoded syntax, including nested calls.
    The scanner fuel bounds syntax traversal only. Unknown loop sites,
    excess call depth and exhausted syntax fuel all return none. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Visit := Nat → Nat → Block → Option Nat

def invokeCost (p : Program) (go : Visit) (j d : Nat) (locked : Bool) :
    Option Nat := do
  let f ← p.fns[j]?
  match f.body with
  | none => return 0
  | some body =>
    match d with
    | 0 => none
    | e+1 =>
      guard (!locked || 0 < e)
      return callCost locked (← go j e body)

def extra (p : Program) (go : Visit) (i d : Nat) (stmt : Stmt) :
    Option Nat := do
  match stmt.kind with
  | .If _ yes no => return max (← go i d yes) (← go i d no)
  | .While head _ _ _ body _ =>
    return cost (← limit i stmt.site) (← go i d head) (← go i d body)
  | .Call _ (.Fn j) _ _ => invokeCost p go j d false
  | .WithLock _ _ j _ => invokeCost p go j d true
  | .Let .. | .Assign .. | .Ghost .. | .Drop .. | .Break 0
  | .Return .. | .BoundsCheck .. | .RangeCheck .. | .VariantCheck .. => some 0
  | _ => none

def scan (p : Program) : Nat → Visit
  | 0,_,_,_ => none
  | _+1,_,_,[] => some 0
  | h+1,i,d,x::xs => do
    return 1 + (← extra p (scan p h) i d x) + (← scan p h i d xs)

def Sound (p : Program) (go : Visit) :=
  ∀ i d xs n, go i d xs = some n → Code p i xs n d

variable {p : Program} {fid n m i j k d s work carry : Nat}
    {op : Op} {code tail : Block} {stmt : Stmt} {l : Loop}
    {a : Advice} {b : Budget} {c : Config Block} {f : Frame Block}
    {xs ys : Spine Block} {ns : List Nat} {more : List (List Nat)}

variable {go : Visit} {locked : Bool}

theorem invokeFits (ok : Sound p go) (ran : invokeCost p go j d locked = some n) :
    Fits p fid (invoke p a j locked) n d := by
  unfold invoke
  split
  · exact .stop (by decide) (by decide)
  simp only [invokeCost,Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
  obtain ⟨f,slot,ran⟩ := ran
  rw [slot]
  simp only
  cases defn : f.body with
  | none =>
    simp only
    split
    · exact .switch
    exact .next
  | some body =>
    rw [defn] at ran
    cases d with
    | zero => contradiction
    | succ d =>
      simp only [Option.bind_eq_some_iff,Option.pure_def] at ran
      obtain ⟨_,deep,_,hit,same⟩ := ran
      cases same
      refine .call (ok _ _ _ _ hit) ?_
      intro yes
      simp [guard,yes] at deep
      omega

#print axioms invokeFits
end Makoto.S1.Raw.EchoBudget
