import LoanCallerSource
import LoanCallerRows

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

def checkWeights (r : Rule) (x : Stream) (i : Nat) : Option Unit := do
  let file ← x.input.evidence[i]?
  let c ← EvidenceRead.read file
  guard (c.profile == "makoto-linear/4" && !c.prepared &&
    decide (c.translation = .direct) && c.parts.isEmpty && c.cuts.isEmpty && c.steps.isEmpty)
  guard (c.weights.all (fun v => v.all (fun w => w.toNat < 2^63)))
  ShortWire.verify 8192 (sent r) c.weights

theorem replay {x : Stream} {i : Nat} {r : Rule} {file : Bytes} {c : Cert}
    (atFile : x.input.evidence[i]? = some file) (decoded : EvidenceRead.read file = some c)
    (ok : (c.profile == "makoto-linear/4" && !c.prepared && decide (c.translation = .direct)
       && c.parts.isEmpty && c.cuts.isEmpty && c.steps.isEmpty) = true)
    (limit : c.weights.all (fun v => v.all (fun w => w.toNat < 2^63)) = true)
    (arithmetic : ShortWire.verify 8192 (sent r) c.weights = some ()) :
    checkWeights r x i = some () := by
  simp only [checkWeights,atFile,decoded,ok,limit,guard,ite_true,pure,bind,
    Option.bind,arithmetic]

abbrev Charge (r : Rule) (x : Stream) (plan : Plan) (i : Nat) :=
  plan.rows[i]? = some (site plan r) ∧
  x.input.statements[i]? = some ((site plan r).id,(generated r).statement) ∧
  checkWeights r x i = some ()

abbrev Accept (gate : Bool) (x : Stream) (plan : Plan) (m : Identity.Manifest) :=
  m.rows.length = 18 + (rules gate).length ∧
    ((rules gate).zipIdx 16).all (fun ri => decide (Charge ri.1 x plan ri.2)) = true

def inspect (label : String) (x : Stream) (doc tree : J) : Option Report := do
  let report ← Step.inspect label x doc tree
  let m ← ledger doc
  let p ← Schema.decode tree
  let plan ← compile p report.shape
  let gate ← origin p
  if Accept gate x plan m then some report else none

def read (label : String) (x : Stream) : Option Report := do
  let doc ← CoreVC.Native.Verify.parse 64 x.ofuda
  let tree ← CoreVC.Native.Verify.parse 256 x.input.core
  inspect label x doc tree

variable {label : String} {x : Stream} {doc tree : J} {report : Report}

theorem inspect_iff : inspect label x doc tree = some report ↔
    Step.inspect label x doc tree = some report ∧
    ∃ m p plan gate, ledger doc = some m ∧ Schema.decode tree = some p ∧
      compile p report.shape = some plan ∧ origin p = some gate ∧ Accept gate x plan m := by
  simp only [inspect,bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨r,h,m,hm,p,hp,plan,hq,g,hg,rest⟩
    split at rest
    next yes =>
      cases Option.some.inj rest
      exact ⟨h,m,p,plan,g,hm,hp,hq,hg,yes⟩
    next => contradiction
  · rintro ⟨h,m,p,plan,g,hm,hp,hq,hg,ok⟩
    exact ⟨_,h,m,hm,p,hp,plan,hq,g,hg,if_pos ok⟩

theorem read_iff : read label x = some report ↔
    ∃ doc tree, CoreVC.Native.Verify.parse 64 x.ofuda = some doc ∧
      CoreVC.Native.Verify.parse 256 x.input.core = some tree ∧
      inspect label x doc tree = some report := by
  simp only [read,bind,Option.bind_eq_some_iff]
  exact ⟨fun ⟨d,e,t,f,g⟩ => ⟨d,t,e,f,g⟩,fun ⟨d,t,e,f,g⟩ => ⟨d,e,t,f,g⟩⟩

theorem refines (ok : read label x = some report) :
    Step.read label x = some report := by
  obtain ⟨d,t,e,f,g⟩ := read_iff.mp ok
  exact Step.read_iff.mpr ⟨d,t,e,f,(inspect_iff.mp g).1⟩

#print axioms inspect_iff
#print axioms refines
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
