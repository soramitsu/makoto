import LoanStep

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

/-! Source obligations for count. The outer written variables are
the borrowed array, remaining byte count and accumulated 16-bit total.
At a nested loop the array is the only mutable variable. The guarded
form dispatches once before the conditional. -/

inductive Rule where
  | start | join | rank | guarded | plus | inner | stay | down | done
  | gateJoin | gateRank | gateInner | deadStay | deadDown | resume | resumeDown | gateDone
  deriving DecidableEq, Repr

structure VC where
  binders : List String
  premises : List String

def VC.extend (v : VC) (vars facts : List String) : VC :=
  ⟨v.binders ++ vars, v.premises ++ facts⟩

def VC.render (v : VC) := Step.Print.print v.binders v.premises

namespace Print
open Step.Print

def num (x : String) := binder x "Int"
def bit (x : String) := binder x "Bool"
def pairs (x : String) := binder x "List MakotoPkg.m_main.T_Pair"
def wide (x : String) := Step.Print.both ("(0 : Int) ≤ " ++ x) (x ++ " ≤ (65535 : Int)")
def keepLen (a b : String) := len a ++ " = " ++ len b
def equal (a b : String) := a ++ " = " ++ b
def imply (p q : String) := "(" ++ p ++ ") → (" ++ q ++ ")"
def flag (t x : String) := equal t ("(decide (" ++ x ++ " > (0 : Int)))")
def invariant := "(x2_total + x2_left) = x0_n"
def decrease := Step.Print.both "(0 : Int) ≤ x1_left" "x2_left < x1_left"
def add := "(x1_total + (1 : Int))"

def initial : VC :=
  ⟨[num "x0_n",pairs "x0_p",pairs "cw0_0",pairs "x1_p",num "x0_left",num "x0_total"],
   [bounds "x0_n",Step.Print.typed "x0_p",Step.Print.typed "cw0_0",keepLen "cw0_0" "x0_p","x1_p = cw0_0",
    "x0_left = x0_n",bounds "x0_left","x0_total = (0 : Int)",wide "x0_total"]⟩

def header (value : Bool) := initial.extend
  [pairs "x2_p",num "x1_left",num "x1_total",bit "t0_0"]
  [Step.Print.typed "x2_p",bounds "x1_left",wide "x1_total","(x1_total + x1_left) = x0_n",
   flag "t0_0" "x1_left",equal "t0_0" (toString value)]

def stopped (w p : String) := (header false).extend [pairs w,pairs p]
  [Step.Print.typed w,keepLen w "x2_p",equal p w]

def called := (header true).extend
  [num "cr5",pairs "cw5_0",pairs "x3_p",num "t1_0",num "x2_left"]
  [bounds "cr5",Step.Print.typed "cw5_0",keepLen "cw5_0" "x2_p","cr5 = (x1_left - (1 : Int))",
   "x3_p = cw5_0","t1_0 = cr5","x2_left = t1_0",bounds "x2_left"]

def updated := called.extend [num "t2_0",num "x2_total"]
  [equal "t2_0" add,wide "t2_0","x2_total = t2_0",wide "x2_total"]

def gated (value : Bool) := updated.extend
  [pairs "cw9_0",pairs "x4_p",bit "t3_0"]
  [Step.Print.typed "cw9_0",keepLen "cw9_0" "x3_p","x4_p = cw9_0",flag "t3_0" "x2_left",
   equal "t3_0" (toString value)]

structure Join where
  parent : VC
  before : String
  first : String
  second : String
  write : String
  after : String
  tag : String
  merge : String
  guarded : Bool

def crossed : Bool → Join
  | false => ⟨updated,"x4_p","t3_0","t4_0","cw13_0","x5_p","ex9","x6_p",false⟩
  | true => ⟨gated true,"x5_p","t4_0","t5_0","cw16_0","x6_p","ex12","x7_p",true⟩

def descend (b : Bool) (exit : Bool) :=
  let j := crossed b
  let zero := equal j.tag "(0 : Int)"
  let one := equal j.tag "(1 : Int)"
  let vs := [pairs j.before,bit j.first,bit j.second]
  let common := [Step.Print.typed j.before,invariant,flag j.first "x0_n"]
  let keep := equal j.first "true"
  let test := flag j.second "x2_left"
  if !exit then j.parent.extend vs (common ++ [keep,test,equal j.second "false"])
  else
    let rest := [pairs j.write,pairs j.after,num j.tag,pairs j.merge]
    let facts := common ++
      ["(" ++ zero ++ ") ∨ (" ++ one ++ ")",imply zero (equal j.first "false"),
       imply one keep,imply one test,imply one (equal j.second "true"),imply one (Step.Print.typed j.write),
       imply one (keepLen j.write j.before),imply one (equal j.after j.write),
       imply zero (equal j.merge j.before),imply one (equal j.merge j.after)]
    j.parent.extend (vs ++ rest) (if j.guarded then facts.map (imply "t3_0 = true") else facts)

def post (s : VC) (rank : Bool) :=
  if rank then (s.extend [] [invariant]).render decrease else s.render invariant

def render : Rule → String
  | .start => initial.render "(x0_total + x0_left) = x0_n"
  | .guarded => (header true).render "x1_left > (0 : Int)"
  | .plus => called.render (wide add)
  | .inner => updated.render invariant
  | .gateInner => (gated true).render invariant
  | .resume => post (gated false) false
  | .resumeDown => post (gated false) true
  | .join => post (descend false true) false
  | .rank => post (descend false true) true
  | .stay => post (descend false false) false
  | .down => post (descend false false) true
  | .gateJoin => post (descend true true) false
  | .gateRank => post (descend true true) true
  | .deadStay => post (descend true false) false
  | .deadDown => post (descend true false) true
  | .done => (stopped "cw16_0" "x7_p").render "x1_total = x0_n"
  | .gateDone => (stopped "cw20_0" "x8_p").render "x1_total = x0_n"

end Print

open Lean Elab Term in
elab "countFormula% " n:str : term => do
  let kind ← match n.getString with
    | "start" => pure Rule.start
    | "join" => pure Rule.join
    | "rank" => pure Rule.rank
    | "guarded" => pure Rule.guarded
    | "plus" => pure Rule.plus
    | "inner" => pure Rule.inner
    | "stay" => pure Rule.stay
    | "down" => pure Rule.down
    | "done" => pure Rule.done
    | "gateJoin" => pure Rule.gateJoin
    | "gateRank" => pure Rule.gateRank
    | "gateInner" => pure Rule.gateInner
    | "deadStay" => pure Rule.deadStay
    | "deadDown" => pure Rule.deadDown
    | "resume" => pure Rule.resume
    | "resumeDown" => pure Rule.resumeDown
    | "gateDone" => pure Rule.gateDone
    | _ => throwError "unsupported caller rule"
  let text := Print.render kind
  let .ok stx := Parser.runParserCategory (← getEnv) `term text |
    throwError "invalid caller statement"
  let formula ← elabType stx
  return mkApp2 (mkConst ``Step.Printed.mk) (mkStrLit text) formula

-- Published statements name every premise, even if the conclusion omits it.
set_option linter.unusedVariables false in
def generated : Rule → Step.Printed
  | .start => countFormula% "start"
  | .join => countFormula% "join"
  | .rank => countFormula% "rank"
  | .guarded => countFormula% "guarded"
  | .plus => countFormula% "plus"
  | .inner => countFormula% "inner"
  | .stay => countFormula% "stay"
  | .down => countFormula% "down"
  | .done => countFormula% "done"
  | .gateJoin => countFormula% "gateJoin"
  | .gateRank => countFormula% "gateRank"
  | .gateInner => countFormula% "gateInner"
  | .deadStay => countFormula% "deadStay"
  | .deadDown => countFormula% "deadDown"
  | .resume => countFormula% "resume"
  | .resumeDown => countFormula% "resumeDown"
  | .gateDone => countFormula% "gateDone"

def Form (r : Rule) := (generated r).formula

def rules : Bool → List Rule
  | false => [.start,.join,.rank,.guarded,.plus,.inner,.stay,.down,.done]
  | true => [.start,.gateJoin,.gateRank,.guarded,.plus,.gateInner,.deadStay,.deadDown,
    .resume,.resumeDown,.gateDone]

theorem complete (r : Rule) : r ∈ rules false ∨ r ∈ rules true := by
  cases r <;> decide

#print axioms complete
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
