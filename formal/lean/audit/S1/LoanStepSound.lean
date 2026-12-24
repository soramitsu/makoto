import LoanStepReader

/-! The prepared matrix, checked weights, canonical statement and
reached helper result all refer to the same decoded certificate. -/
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


def Witness (r : Rule) (t : Index) (i : Nat) :=
  let n := expectedRow t.plan r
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

def Called (p : Schema.Program) :=
  ∀ (s : Frame) (a : Steps.Input) (o : Choice) (x : Int), 0 < x → x ≤ 255 →
    ∃ y t, Octet y ∧ y = x-1 ∧ invoke p o.val (retained s x a.value) .step = some t ∧
      Ensured p 10 (argument x a.value)
        (fun v u => v = some (.num .u8 y) ∧ u 1 = some a.write.value) (t 5) t

theorem applyStep (services : Interface p) (code : specification p 10 = some Contracts.helper)
    (first : Form .overflow) (last : Form .result) : Called p := by
  rw [elaborated] at first last
  intro s a o x pos upper
  have fit : Octet x := ⟨by omega,upper⟩
  obtain ⟨y,range,result⟩ := Steps.helper first last a fit pos
  have pre : Satisfied (argument x a.value) none Contracts.helper.pre := by
    simp [Satisfied,Contracts.helper,CoreVC.eval,Bridge.compute,scalarState,Contracts.number,Value.num,
      argument,bindArray,setSlot,pos]
  obtain ⟨t,ran,post⟩ := step_post services code s a o fit pre
  exact ⟨y,t,range,result,ran,by rw [result]; exact post⟩

structure Verified (label : String) (t : Index) (p : Schema.Program) (report : Report) : Prop where
  index : Indexed label t p report
  shape : origin p = some (t.plan.sub,t.plan.stepDone)
  slots : layout p 10 = some Recognize.stepLayout
  spec : specification p 10 = some Contracts.helper
  count : 2 ≤ t.manifest.rows.length
  subtraction : Witness .overflow t (t.manifest.rows.length-2)
  returned : Witness .result t (t.manifest.rows.length-1)
  call : Called p

theorem checked (index : Indexed label t p report) (services : Interface p)
    (ok : Accept p t.stream t.plan t.manifest) : Verified label t p report := by
  obtain ⟨shape,slots,code,len,one,two⟩ := ok
  have sub := position index one
  have post := position index two
  exact ⟨index,shape,slots,code,len,sub,post,
    applyStep services code sub.2.2.2.1 post.2.2.2.1⟩

#print axioms position
#print axioms applyStep
#print axioms checked
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
