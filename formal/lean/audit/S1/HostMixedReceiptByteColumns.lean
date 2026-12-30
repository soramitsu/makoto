import HostMixedReceiptPublic

/-! Two quotients occur in a low-byte comparison, one from the
    claim and another from the body. Retain their separate columns,
    even when both quotients must agree. The pair rule also retains
    the reads before the two point updates. These are additional
    checks after the independent proof of the original property. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Subgoals
open NativeProof EvidenceReplay

def bag (g : Obligation) (size : Nat) (hs : List Term) (claim : Term) : Obligation :=
  let first := Reads.fresh g
  {g with binders := g.binders ++ (List.range size).map (fun i => ⟨first+i,.MathInt,.result⟩)
          hyps := hs
          claim := claim}

def alias (g : Obligation) (j : Nat) : Term := Reads.aux (Reads.fresh g + j)

def unsigned (x : Term) (bound : Int) : List Term :=
  [.bin .le (.int 0) x,.bin .le x (.int bound)]

def tie (t : Term) (v : Term) : Term := .bin .eq t v

def group (t : Term) (v : Term) (bound : Int) : List Term :=
  tie t v :: unsigned v bound

def quotient (x q : Term) : Expansion.Quotient := ⟨x,256,q⟩

def remainder (x q : Term) : Term := .bin .sub x (quotient x q).times

def codec (g : Obligation) : Option Obligation := do
  let [x,l,m,h,k,buf] := g.binders.map (Term.var ∘ Var.name) | none
  let .bin .eq (.get _ xs (.int 0)) (.get _ (.app _ (.cons src .nil)) (.int 0)) := g.claim | none
  guard (x == src && buf == xs)
  let q := alias g 0
  let r := alias g 1
  let lowByte := remainder x r
  let hs := unsigned x 65535 ++ group l lowByte 65535 ++ group m lowByte 255 ++
    group h q 65535 ++ group k q 255 ++
    [tie (.len buf) (.int 2),(quotient x q).limits,(quotient x r).limits]
  return bag g 2 hs (tie lowByte (remainder x q))

def pair (g : Obligation) : Option Obligation := do
  let [a,b,x,y,i,c,j,d,k,u,l,v,t] := g.binders.map (Term.var ∘ Var.name) | none
  let .bin .eq target (.bin .mod diff (.int 256)) := g.claim | none
  guard (target == t && diff == Term.bin .sub x y)
  let q := alias g 0
  let r := alias g 3
  let value := remainder diff r
  let z := Term.int 0
  let maxLen := 67108864
  let hs := unsigned (.len a) maxLen ++ unsigned (.len b) maxLen ++
    unsigned x 255 ++ unsigned y 255 ++
    [tie (.len a) (.int 4),tie (.len b) (.int 3),tie (alias g 1) z,tie (alias g 2) z,
      tie i z,.bin .lt z (.len a),tie (.len c) (.len a)] ++ unsigned (.len a) maxLen ++
    [tie j z,.bin .lt z (.len b),tie (.len d) (.len b)] ++ unsigned (.len b) maxLen ++
    [tie k z,.bin .lt z (.len a)] ++ group u x 255 ++
    [tie l z,.bin .lt z (.len b)] ++ group v y 255 ++ group t value 255 ++
    [(quotient diff q).limits,(quotient diff r).limits]
  return bag g 4 hs (tie value (remainder diff q))

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {x a b : Term}

theorem uniqueDivision
    (left : (quotient x a).limits.holds p ρ)
    (right : (quotient x b).limits.holds p ρ) :
    (tie (remainder x a) (remainder x b)).holds p ρ := by
  simp [tie,remainder,quotient,Expansion.Quotient.limits,Expansion.Quotient.times,numeric] at *
  omega

end Receipts.Subgoals

#print axioms Receipts.Subgoals.uniqueDivision
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
