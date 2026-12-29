import HostMixedReceiptTruncatingRows

/-! Prefix obligations in the recursive sum and sum-update declarations.
    Shortening has a separate empty case. Preserve the order of the
    instantiated reads, including the additional update equation when
    a prior recursive result is available. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.ContextPlan
open HostReserve.VC.Package

def zero := Term.int 0
def one := Term.int 1
def plus (x y : Term) := Term.bin .add x y
def minus (x y : Term) := Term.bin .sub x y
def inside (i n : Term) := (zero.le i).and (i.lt n)
def indexFact (i n t : Term) := (i.lt n).imp (Named.bounded t)
def defaultAt (i n t : Term) := either (i.lt n) (t.eq zero)

def shortened (n k : Term) :=
  either ((n.eq zero).and (k.eq zero)) ((zero.lt n).and (k.eq (minus n one)))

def descent (n k : Term) := (zero.le n).and (k.lt n)

def prefixColumn (g : Obligation) (offset : Nat) : Var :=
  ⟨Named.next g + offset,.Seq (.Int .U64),.result⟩

def withPrefix (g : Obligation) (offset extra : Nat) : List Var :=
  Named.extend g offset ++ [prefixColumn g offset] ++
    (List.range' (Named.next g+offset+1) extra).map (fun i => ⟨i,.MathInt,.result⟩)

def firstFact (n t : Term) := (Term.prop true).imp (indexFact zero n t)

def sumStep (g : Obligation) : Obligation :=
  let n := (Named.arg g 0).len
  let k := (Term.var (prefixColumn g 0).name).len
  let a := Named.symbol g 1
  let b := Named.symbol g 2
  let hs := [(n.eq zero).not,firstFact n a,(Term.prop true).imp (indexFact one n b),
             shortened n k,defaultAt zero n a,defaultAt one n b]
  { g with binders := withPrefix g 0 2, hyps := hs, claim := descent n k }

def updatePremises (g : Obligation) (n k : Term) : List Term :=
  let v := Named.arg g
  Named.limited (v 2) ++ [zero.le (v 1),(v 1).lt n,(v 3).len.eq k]

def samePrefix (g : Obligation) : Obligation :=
  let v := Named.arg g
  let n := (v 0).len
  let k := (Term.var (prefixColumn g 0).name).len
  let j := minus n one
  let a := Named.symbol g 1
  let b := Named.symbol g 2
  let hs := updatePremises g n k ++
    [(v 1).eq j,(zero.le j).imp (indexFact j n b),(zero.le j).imp (indexFact j k a),
     shortened n k,(inside j k).imp (a.eq b),
     either (inside j k) (a.eq zero),either (inside j n) (b.eq zero)]
  { g with
    binders := withPrefix g 0 2, hyps := hs,
    claim := either (j.lt zero) (either (k.le j) (a.eq (v 2))) }

def sumEquation (s t a b : Term) := t.eq (plus (minus s a) b)

def recursiveStep (g : Obligation) (bound prior : Bool) : Obligation :=
  let v := Named.arg g
  let n := (v 0).len
  let i := v 1
  let z := v 2
  let pos := if prior then 2 else 0
  let k := (Term.var (prefixColumn g pos).name).len
  let name := Named.symbol g
  let a := name (pos + (if prior then 2 else 1))
  let b := name (pos + (if prior then 3 else 2))
  let c := name (pos + (if prior then 4 else 3))
  let d := name (pos + (if prior then 1 else 4))
  let updated := sumEquation (name 1) (name 0) d z
  let facts := [firstFact n a,firstFact k b]
  let reads := [(zero.le i).imp (indexFact i n c),(zero.le i).imp (indexFact i k d),
                indexFact i n c,indexFact i k d]
  let sameZero := (inside zero k).imp (b.eq a)
  let sameIndex := (inside i k).imp (d.eq c)
  let base := updatePremises g n k ++ [((v 1).eq (minus n one)).not]
  let hs :=
    if prior then
      base ++ [updated] ++ facts ++ reads ++
      [((Named.bounded z).and (inside i k)).imp updated,shortened n k,sameIndex,sameZero,
       defaultAt i k d,defaultAt zero n a,(zero.eq i).imp (b.eq d),
       defaultAt zero k b,(i.eq zero).imp (c.eq a)]
    else if bound then
      base ++ facts ++ reads ++
      [shortened n k,sameZero,sameIndex,defaultAt zero n a,defaultAt zero k b,
       (i.eq zero).imp (c.eq a),(i.eq zero).imp (d.eq b),defaultAt i k d]
    else base ++ facts ++ [shortened n k,sameZero,defaultAt zero n a,defaultAt zero k b]
  { g with
    binders := withPrefix g pos (if bound then 4 else 2), hyps := hs,
    claim := if bound then inside i k else descent n k }

def sumProjection (g : Obligation) : Option Obligation := do
  guard (DeclarationRows.accepts Ledger.Decl.recipes g)
  let v := Named.arg g
  let n := (v 0).len
  let k := (v 3).len
  let cut := fun s => Term.part s zero (minus n one)
  if g.claim = descent n (cut (v 0)).len then some (sumStep g)
  else if g.claim = (cut (.set false (v 0) (v 1) (v 2))).eq (v 3) then some (samePrefix g)
  else if g.claim = descent n k then some (recursiveStep g false false)
  else if g.claim = inside (v 1) k then
    let total := fun s => Term.app 0 (.cons s .nil)
    let old := Term.get (.Int .U64) (v 3) (v 1)
    let prior := sumEquation (total (v 3)) (total (.set false (v 3) (v 1) (v 2))) old (v 2)
    some (recursiveStep g true (decide (prior ∈ g.hyps)))
  else none

theorem sumValid [m : Meaning] {p : Schema.Program} {g h : Obligation}
    (eqs : Raw.Full.Goal.Follows p m) (seen : Ledger.recognized p = true)
    (made : sumProjection g = some h) : g.Valid p := by
  apply DeclarationRows.accepted (rs := Ledger.Decl.recipes) eqs seen
  by_cases failed : DeclarationRows.accepts Ledger.Decl.recipes g = true
  · exact failed
  simp [sumProjection,failed,guard] at made
  cases made

end Receipts.ContextPlan

#print axioms Receipts.ContextPlan.sumValid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
