import LoanStepArithmetic

/-! Infer and check the helper's annotated body, source bindings, record
layout and two arithmetic positions against a single receipt stream. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000


def origin (p : Schema.Program) : Option (Nat × Nat) := do
  let [.Struct row,.Struct pair] := p.types | none
  guard (row.name.modName == "main" && row.name.name == "Row" &&
    pair.name.modName == "main" && pair.name.name == "Pair" &&
    row.origin.isNone && pair.origin.isNone && !row.linear && !pair.linear &&
    !row.copy && !pair.copy)
  let [⟨bytes,.Array (.Int .U8) 6⟩,⟨flag,.Int .U8⟩] := row.fields | none
  let [⟨left,.Struct 0⟩,⟨right,.Struct 0⟩] := pair.fields | none
  guard (bytes == "bytes" && flag == "flag" && left == "left" && right == "right")
  let f ← p.fns[10]?
  guard (f.name.modName == "main" && f.name.name == "step" &&
    Recognize.signature p 10 [false,false,false])
  let [⟨.Source x 0,.Int .U8,false,false,_⟩,⟨.Source a 0,.Array (.Struct 1) 2,false,false,_⟩,
       ⟨.Temp 0,.Int .U8,false,false,_⟩] := f.locals | none
  guard (x == "x" && a == "p")
  let [⟨.Call none (.Fn 8) [.Mut ⟨1,[]⟩] [],0,_⟩,
       ⟨.Let 2 (.Binary .Sub (.Copy 0) (.Const (.Int "1" .U8))),sub,_⟩,
       ⟨.Return (some (.Copy 2)),out,_⟩] := (← f.body) | none
  guard (0 < sub && sub < out)
  return (sub,out)

def expectedRow (plan : Plan) : Rule → Need
  | .overflow => ⟨"step",plan.sub,"overflow",1⟩
  | .result => ⟨"step",plan.stepDone,"postcondition",1⟩

def checkWeights (r : Rule) (x : Stream) (i : Nat) : Option Unit := do
  let file ← x.input.evidence[i]?
  let c ← EvidenceRead.read file
  guard (c.profile == "makoto-linear/4" && !c.prepared &&
    decide (c.translation = .direct) && c.parts.isEmpty && c.cuts.isEmpty && c.steps.isEmpty)
  guard (c.weights.all (fun v => v.all (fun w => w.toNat < 2^63)))
  ShortWire.verify 8192 (sent r) c.weights

abbrev Charge (r : Rule) (x : Stream) (plan : Plan) (i : Nat) :=
  plan.rows[i]? = some (expectedRow plan r) ∧
  x.input.statements[i]? = some ((expectedRow plan r).id,(generated r).statement) ∧
  checkWeights r x i = some ()

abbrev Accept (p : Schema.Program) (x : Stream) (plan : Plan) (m : Identity.Manifest) :=
  origin p = some (plan.sub,plan.stepDone) ∧
  layout p 10 = some Recognize.stepLayout ∧ specification p 10 = some Contracts.helper ∧
  2 ≤ m.rows.length ∧ Charge .overflow x plan (m.rows.length-2) ∧
    Charge .result x plan (m.rows.length-1)

def inspect (label : String) (x : Stream) (doc tree : J) : Option Report := do
  let report ← Receipt.inspect label x doc tree
  let m ← ledger doc
  let p ← Schema.decode tree
  let plan ← compile p report.shape
  if Accept p x plan m then some report else none

def read (label : String) (x : Stream) : Option Report := do
  let doc ← CoreVC.Native.Verify.parse 64 x.ofuda
  let tree ← CoreVC.Native.Verify.parse 256 x.input.core
  inspect label x doc tree

variable {label : String} {x : Stream} {doc tree : J} {report : Report}

theorem inspect_iff : inspect label x doc tree = some report ↔
    Receipt.inspect label x doc tree = some report ∧
    ∃ m p plan, ledger doc = some m ∧ Schema.decode tree = some p ∧
      compile p report.shape = some plan ∧ Accept p x plan m := by
  simp only [inspect,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨r,h,m,hm,p,hp,plan,hq,rest⟩
    split at rest
    next yes =>
      cases Option.some.inj rest
      exact ⟨h,m,p,plan,hm,hp,hq,yes⟩
    next => contradiction
  · rintro ⟨h,m,p,plan,hm,hp,hq,ok⟩
    exact ⟨_,h,m,hm,p,hp,plan,hq,if_pos ok⟩

theorem read_iff : read label x = some report ↔
    ∃ doc tree, CoreVC.Native.Verify.parse 64 x.ofuda = some doc ∧
      CoreVC.Native.Verify.parse 256 x.input.core = some tree ∧
      inspect label x doc tree = some report := by
  simp only [read,bind,Option.bind_eq_some_iff]
  exact ⟨fun ⟨d,e,t,f,g⟩ => ⟨d,t,e,f,g⟩,fun ⟨d,t,e,f,g⟩ => ⟨d,e,t,f,g⟩⟩

theorem refines (ok : read label x = some report) :
    Receipt.read label x = some report := by
  obtain ⟨d,t,e,f,g⟩ := read_iff.mp ok
  exact Receipt.read_iff.mpr ⟨d,t,e,f,(inspect_iff.mp g).1⟩

#print axioms inspect_iff
#print axioms refines
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
