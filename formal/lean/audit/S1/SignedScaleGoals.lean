import SignedScaleSyntax
import FlowTerms

/-! The cut keeps both original arguments and havoced signed locals.
Invariant proofs receive earlier clauses in order. The two return
clauses share one exit context. -/
namespace Makoto.S1.SignedScale
open Bridge (Env Term Goal Carrier Holds Valid Inventory Fits)

abbrev Vars := List (String × Carrier)

def checks (site : Nat) (kind : String) (vars : Vars) (learn : Bool) :
    List Term → Nat → List Term → List Goal
  | _,_,[] => []
  | hs,i,c::cs =>
    let id := "main::scale#s" ++ toString site ++ "." ++ kind ++ "." ++ toString i
    ⟨id,kind,vars,hs,c⟩ :: checks site kind vars learn (if learn then hs ++ [c] else hs) (i+1) cs

def Checks (vs : Vars) (hs cs : List Term) := ∀ ρ, Fits vs ρ → Holds hs ρ → Holds cs ρ

def entryVars : Vars :=
  [("x0_seed",.int),("x0_factor",.int),("x0_bias",.int),("x0_n",.int),("x0_out",.int)]

def loopVars : Vars := entryVars ++ [("x1_n",.int),("x1_out",.int),("t0_0",.bool)]
def mulVars : Vars := loopVars ++ [("t1_0",.int)]
def addVars : Vars := mulVars ++ [("t2_0",.int),("x2_out",.int)]
def stepVars : Vars := addVars ++ [("t3_0",.int),("x2_n",.int)]

def word (t : Term) : Term :=
  .and (.le (.int (-9223372036854775808)) t) (.le t (.int 9223372036854775807))

def bindInt (i : Nat) (x : Term) : List Term := [.eq (.var i) x,word (.var i)]

def product : Term := .mul (.var 5) (.var 1)
def sum : Term := .add (.var 8) (.var 6)
def dec : Term := .sub (.var 5) (.int 1)
def rank : Term := .and (.le (.int 0) (.var 5)) (.lt (.var 12) (.var 5))

namespace Shape

def inv (q : Shape) (n y : Nat) : List Term :=
  let delta := Term.sub (.int q.cap) (.var n)
  [.le (.int 0) (.var n),.le (.var n) (.int q.cap),
   .le (.sub (.int q.base) (.mul delta (.int q.fall))) (.var y),
   .le (.var y) (.add (.int q.top) (.mul delta (.int q.rise)))]

def entry (q : Shape) : List Term :=
  [word (.var 0),word (.var 1),word (.var 2),.le (.int 0) (.var 0),.le (.var 0) (.int q.cap),
   .le (.int q.low) (.var 1),.le (.var 1) (.int q.high),.le (.int q.base) (.var 2),
   .le (.var 2) (.int q.top)] ++ bindInt 3 (.var 0) ++ bindInt 4 (.var 2)

def cut (q : Shape) (take : Bool) :=
  q.entry ++ [word (.var 5),word (.var 6)] ++ q.inv 5 6 ++
    [.eq (.var 7) (.decide (.gt (.var 5) (.int 0))),.eq (.var 7) (.bool take)]

def scaled (q : Shape) := q.cut true ++ bindInt 8 product
def added (q : Shape) := q.scaled ++ bindInt 9 sum ++ bindInt 10 (.var 9)
def body (q : Shape) := q.added ++ bindInt 11 dec ++ bindInt 12 (.var 11)

def exit (q : Shape) : List Term :=
  [.le (.int q.lower) (.var 6),.le (.var 6) (.int q.upper)]

def goals (q : Shape) :=
  checks 2 "invariant_entry" entryVars true q.entry 1 (q.inv 3 4) ++
  checks 2 "invariant_preserved" stepVars true q.body 1 (q.inv 12 10) ++
  checks 2 "termination" stepVars false (q.body ++ q.inv 12 10) 1 [rank] ++
  checks 4 "overflow" loopVars false (q.cut true) 1 [word product] ++
  checks 5 "overflow" mulVars false q.scaled 1 [word sum] ++
  checks 7 "overflow" addVars false q.added 1 [word dec] ++
  checks 9 "postcondition" loopVars false (q.cut false) 1 q.exit

end Shape

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.goals
  printed : v.wellFormed true = true

theorem signed_literals :
    (Term.int (-1)).infer [] = none ∧
    (Term.int (-1)).infer [] true = some .int ∧
    (Term.eq (.ite (.truth true) (.int (-1)) (.int 0)) (.int 1)).infer [] true = some .prop ∧
    (Term.eq (.ite (.truth true) (.int (-1)) (.int 0)) (.int 1)).infer [] = none ∧
    (Term.mul (.var 0) (.int (-1))).infer [("b",.bool)] true = none := by decide +kernel

theorem matches_unique {q : Shape} {v w : Inventory} (a : Matches q v) (b : Matches q w) :
    v = w := by
  have h := a.printed
  have k := b.printed
  simp only [Inventory.wellFormed,Inventory.scoped,Bool.and_eq_true,beq_iff_eq] at h k
  have eq := a.raw.symm.trans b.raw
  cases v
  cases w
  exact Inventory.mk.injEq .. |>.mpr ⟨h.1.1.1.trans k.1.1.1.symm,eq,
    h.2.trans ((congrArg (List.map Goal.lines) eq).trans k.2.symm)⟩

end Makoto.S1.SignedScale
