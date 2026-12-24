import LoanCallerReader
import LoanCallerRule0
import LoanCallerRule1
import LoanCallerRule2
import LoanCallerRule3
import LoanCallerRule4
import LoanCallerRule5
import LoanCallerRule6
import LoanCallerRule7
import LoanCallerRule8
import LoanCallerRule9
import LoanCallerRule10
import LoanCallerRule11
import LoanCallerRule12
import LoanCallerRule13
import LoanCallerRule14
import LoanCallerRule15
import LoanCallerRule16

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

/-! Retain the decoded certificate at the exact ledger position,
including its successful arithmetic checks. All caller rules are
derived before the two supported control shapes are instantiated. -/

theorem arithmetic {r : Rule} {ws : List Weights} (verified : Run r ws) :
    Unreachable r ∧ Form r := by
  have impossible := refutation verified
  refine ⟨impossible,?_⟩
  cases r with
  | start => exact valid_start impossible
  | join => exact valid_join impossible
  | rank => exact valid_rank impossible
  | guarded => exact valid_guarded impossible
  | plus => exact valid_plus impossible
  | inner => exact valid_inner impossible
  | stay => exact valid_stay impossible
  | down => exact valid_down impossible
  | done => exact valid_done impossible
  | gateJoin => exact valid_gateJoin impossible
  | gateRank => exact valid_gateRank impossible
  | gateInner => exact valid_gateInner impossible
  | deadStay => exact valid_deadStay impossible
  | deadDown => exact valid_deadDown impossible
  | resume => exact valid_resume impossible
  | resumeDown => exact valid_resumeDown impossible
  | gateDone => exact valid_gateDone impossible

def Witness (r : Rule) (t : Index) (i : Nat) :=
  let n := site t.plan r
  AtRow t n i ∧ t.stream.input.statements[i]? = some (n.id,(generated r).statement) ∧
  Unreachable r ∧ Form r ∧
  ∃ key file raw c, t.manifest.rows[i]? = some (n.id,key,file) ∧
    t.stream.input.evidence[i]? = some raw ∧ t.certs[i]? = some c ∧
    Identity.hash "goal" (Identity.goal t.manifest (generated r).statement) = some key ∧
    Identity.hash "evidence" raw = some file ∧ EvidenceRead.read raw = some c ∧
    EvidenceWire.canonical c = some raw ∧ c.id = n.id ∧ Identity.spell c.goal = key ∧
    Identity.spell c.base = t.manifest.base ∧ c.profile = "makoto-linear/4" ∧
    c.prepared = false ∧ c.translation = .direct ∧ Run r c.weights

variable {r : Rule} {t : Index} {p : Schema.Program} {report : Report}
  {i : Nat} {label : String} {x : Stream}

theorem decode {file : Bytes} {c : Cert}
    (atFile : x.input.evidence[i]? = some file) (parsed : EvidenceRead.read file = some c)
    (ok : checkWeights r x i = some ()) :
    c.profile = "makoto-linear/4" ∧ c.prepared = false ∧ c.translation = .direct ∧
    Run r c.weights := by
  simp [checkWeights,atFile,parsed,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨profile,original,direct,_⟩,limits,pass⟩ := ok
  exact ⟨profile,original,direct,List.all_eq_true.mpr
    (fun a b => List.all_eq_true.mpr fun w h => decide_eq_true (limits a b w h)),pass⟩

theorem position (index : Indexed label t p report) (ok : Charge r t.stream t.plan i) :
    Witness r t i := by
  obtain ⟨found,printed,weights⟩ := ok
  have atIndex := ordered index found
  obtain ⟨body,key,name,file,c,row,text,given,fileAt,goalHash,fileHash,parsed,canonical,
    id,g,b,_⟩ := named atIndex
  cases (Prod.mk.inj (Option.some.inj (text.symm.trans printed))).2
  obtain ⟨a,d,e,pass⟩ := decode given parsed weights
  obtain ⟨no,proved⟩ := arithmetic pass
  exact ⟨atIndex,printed,no,proved,key,name,file,c,row,given,fileAt,goalHash,fileHash,
    parsed,canonical,id,g,b,a,d,e,pass⟩

def Issued (gate : Bool) (t : Index) :=
  ∀ r i, (r,i) ∈ (rules gate).zipIdx 16 → Witness r t i

theorem invoices (index : Indexed label t p report) {gate : Bool}
    (ok : Accept gate t.stream t.plan t.manifest) : Issued gate t := by
  intro r i member
  exact position index (of_decide_eq_true (List.all_eq_true.mp ok.2 (r,i) member))

theorem conclusion {gate : Bool} (atRows : Issued gate t) (r : Rule)
    (member : r ∈ rules gate) : Form r := by
  obtain ⟨i,included⟩ : ∃ i, (r,i) ∈ (rules gate).zipIdx 16 := by
    have projected : r ∈ ((rules gate).zipIdx 16).map Prod.fst := by simpa using member
    obtain ⟨⟨k,i⟩,h,e⟩ := List.mem_map.mp projected
    cases e
    exact ⟨i,h⟩
  exact (atRows r i included).2.2.2.1

theorem applies {gate : Bool} (helper : Step.Verified label t p report)
    (caller : Issued gate t) : Rules := by
  have sub := helper.subtraction.2.2.2.1
  have post := helper.returned.2.2.2.1
  have value := conclusion caller
  clear caller
  cases gate
  · apply Canonical.previous
    exact ⟨value .start (by decide +kernel),
      value .join (by decide +kernel),
      value .rank (by decide +kernel),
      value .guarded (by decide +kernel),
      value .plus (by decide +kernel),
      value .inner (by decide +kernel),
      value .stay (by decide +kernel),
      value .down (by decide +kernel),
      value .done (by decide +kernel),sub,post⟩
  · apply Release.rules
    exact ⟨value .start (by decide +kernel),
      value .gateJoin (by decide +kernel),
      value .gateRank (by decide +kernel),
      value .guarded (by decide +kernel),
      value .plus (by decide +kernel),
      value .gateInner (by decide +kernel),
      value .resume (by decide +kernel),
      value .resumeDown (by decide +kernel),
      value .gateDone (by decide +kernel),sub,post⟩

structure Verified (label : String) (t : Index) (p : Schema.Program) (report : Report)
    (gate : Bool) : Prop where
  source : origin p = some gate
  count : t.manifest.rows.length = 18 + (rules gate).length
  step : Step.Verified label t p report
  caller : Issued gate t
  runs : Runs p report.shape

theorem checked {gate : Bool} (shape : Recognize.recognize p = some report.shape)
    (helper : Step.Verified label t p report) (found : origin p = some gate)
    (accepted : Accept gate t.stream t.plan t.manifest) :
    Verified label t p report gate := by
  have issued := invoices helper.index accepted
  exact ⟨found,accepted.1,helper,issued,viaTable shape (applies helper issued)⟩

#print axioms arithmetic
#print axioms position
#print axioms conclusion
#print axioms applies
#print axioms checked
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
