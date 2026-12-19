import ArraySyntax
import ProjectionRangeProof
import Loans

/-! Regenerate one item per reached check, retaining the formal order of
the helper and the statement order of the caller. Only reference arguments
participate in pairwise tests. Requirements keep their declaration order. -/
namespace Makoto.S1.ArrayCall
open Projection Loans

abbrev Facts := List (E .prop)

structure Context where
  vars : List Decl
  facts : Facts

def Arg.wf (i : Nat) : Arg → E .prop
  | .slice .. => sliceWF (.bv i)
  | _ => word 8 (.iv i)

def Shape.helper (q : Shape) : List Row :=
  let bs := q.args.map fun (name,a) =>
    ("x0_" ++ name,match a with | .slice .. => Kind.bytes | _ => .int)
  let hs := (q.args.zipIdx.map fun ((_,a),i) => a.wf i) ++
    (q.needs.map fun i => E.gt (.len (.bv i)) (.num 0))
  let n := q.args.length
  row "put" 0 "bounds" 1 bs hs (.lt (.num q.pos) (.len (.bv q.target))) ::
    match q.source with
    | .value _ | .drop .. | .take _ => []
    | .get i k =>
      [row "put" 1 "bounds" 1 (bs ++ [("t0_0",.int)])
        (hs ++ [.eq (.iv n) (.num q.pos),word 64 (.iv n),.lt (.iv n) (.len (.bv q.target))])
        (.lt (.num k) (.len (.bv i)))]

def Cond.test (c : Cond) : E .prop :=
  let rhs := match c.right with | .reg i => E.iv i | .lit n => E.num n
  if c.strict then .lt (.iv c.left) rhs else .le (.iv c.left) rhs

def Shape.start (q : Shape) : Context :=
  ⟨("x0_p",.bytes) :: q.inputs.map (fun x => ("x0_" ++ x.1,.int)),
   [arrayWF q.n] ++ (q.inputs.zipIdx.map fun ((_,a),i) =>
     word (match a with | .size => 64 | .byte | .box => 8) (.iv (i+1))) ++ q.requires.map Cond.test⟩

def temp (i : Nat) : Decl := ("t" ++ toString i ++ "_0",.int)

def Step.binders : Step → List Decl
  | .range _ _ _ t => [temp t,temp (t+1)]
  | .index _ _ t | .add _ _ _ t | .sub _ _ _ t => [temp t]

def bindNum (dst : Nat) (v : E .int) : Facts := [.eq (.iv dst) v,word 64 (.iv dst)]

def Step.more : Step → Facts
  | .add d i k _ => bindNum d (.add (.iv i) (.num k))
  | .sub d i k _ => bindNum d (.sub (.iv i) (.num k))
  | .index d i _ => bindNum d (.iv i) ++ [.lt (.iv d) (.len (.bv 0))]
  | .range d l h _ => bindNum d (.iv l) ++ bindNum (d+1) (.iv h) ++
      [.le (.iv d) (.iv (d+1)),.le (.iv (d+1)) (.len (.bv 0))]

def Context.next (c : Context) (b : Step) : Context :=
  ⟨c.vars ++ b.binders,c.facts ++ b.more⟩

def Step.goals (c : Context) (j : Nat) : Step → List Row
  | .add _ i k _ => [row "fill" j "overflow" 1 c.vars c.facts (word 64 (.add (.iv i) (.num k)))]
  | .sub _ i k _ => [row "fill" j "overflow" 1 c.vars c.facts (word 64 (.sub (.iv i) (.num k)))]
  | .index _ i _ => [row "fill" j "bounds" 1 c.vars c.facts (.lt (.iv i) (.len (.bv 0)))]
  | .range _ l h _ =>
    [row "fill" j "bounds" 1 c.vars c.facts (.le (.iv l) (.iv h)),
     row "fill" j "bounds" 2 c.vars c.facts (.le (.iv h) (.len (.bv 0)))]

def checks (c : Context) (j : Nat) : List Step → List Row
  | [] => []
  | b :: bs => b.goals c j ++ checks (c.next b) (j+1) bs

def outside (i l h : Nat) : E .prop := .or (.lt (.iv i) (.iv l)) (.le (.iv h) (.iv i))

def apartTerm : List Proj → List Proj → E .prop
  | [.index i],[.index j] => .ne (.iv i) (.iv j)
  | [.index i],[.range l h] | [.range l h],[.index i] => outside i l h
  | [.range a b],[.range c d] =>
    .or (.eq (.iv a) (.iv b)) (.or (.eq (.iv c) (.iv d))
      (.or (.le (.iv b) (.iv c)) (.le (.iv d) (.iv a))))
  | _,_ => .lt (.num 0) (.num 0)

def pairTerm (g h : Loan) : Facts :=
  if g.exclusive || h.exclusive then [apartTerm g.place.path h.place.path] else []

def pairTerms : List Loan → Facts
  | [] => []
  | g :: gs => gs.flatMap (pairTerm g) ++ pairTerms gs

def requirement (gs : List Loan) (i : Nat) : E .prop :=
  match gs.find? (fun g => g.formal == i) with
  | some ⟨_,⟨_,[.range l h]⟩,_,_⟩ => .gt (.len (.slice (.bv 0) (.iv l) (.iv h))) (.num 0)
  | _ => .lt (.num 0) (.num 0)

def numbered (c : Context) (j : Nat) (k : String) (xs : Facts) :=
  xs.zipIdx.map fun (t,i) => row "fill" j k (i+1) c.vars c.facts t

def Shape.finalCtx (q : Shape) := q.steps.foldl Context.next q.start

def Shape.goals (q : Shape) (gs : List Loan) :=
  q.helper ++ checks q.start 0 q.steps ++
  numbered q.finalCtx q.steps.length "disjoint" (pairTerms gs) ++
  numbered q.finalCtx q.steps.length "precondition" (q.needs.map (requirement gs))

end Makoto.S1.ArrayCall
