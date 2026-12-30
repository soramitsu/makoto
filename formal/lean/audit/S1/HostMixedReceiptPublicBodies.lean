import HostMixedReceiptPosition

/-! Recover each body and its own positional evidence from the parsed version-two
    table. The offset includes the complete specification prefix. A body with
    no questions still has its own decoded slot and a successful generation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.PublicBodies
open NativeProof EvidenceReplay

variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}
    {i j : Nat} {f : Func} {code : Raw.Block}

/-- These checks use the given base and observed goal digest. Authenticating
    the release and computing those digests are separate obligations. -/
def Witnessed (profile : String) (base : Bytes) (rows : List Bytes)
    (d : Document) (p : Schema.Program) (ls : List Ukehi.Line)
    (n : Nat) (l : Ukehi.Line) : Prop :=
  ∃ q raw c digest, d.goals[n]? = some q ∧ q.key = l.1 ∧ ls[n]? = some l ∧
    lookup ls l.1.id = [l] ∧ render p l = some q.text ∧ rows[n]? = some raw ∧
    EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
    EvidenceRead.digest (.str q.digest) = some digest ∧
    c.toExpected = ⟨profile,base,l.1.id,digest⟩ ∧
    Subgoals.total.run p raw l.2 = true ∧
    ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p l.2

variable (table : Table.Checked bs observer profile base rows d p t ls)
include table

theorem line {l : Ukehi.Line} (pos : ls[j]? = some l) :
    Witnessed profile base rows d p ls j l := by
  obtain ⟨k,g⟩ := l
  have atKey : (d.goals.map Observed.key)[j]? = some k := by
    change d.inventory.goals[j]? = _
    rw [← table.printed.bound.labels,List.getElem?_map,pos]
    rfl
  rw [List.getElem?_map] at atKey
  obtain ⟨q,here,rfl⟩ := Option.map_eq_some_iff.mp atKey
  obtain ⟨cs,recorded⟩ := table.recorded
  have hit := Subgoals.answered table.replayed here
  obtain ⟨raw,c,digest,_,atRaw,_,parsed,canonical,ref,identity,_,atLine,unique,text,valid⟩ :=
    Subgoals.total.discharged table.audited recorded here hit
  cases Option.some.inj (pos.symm.trans atLine)
  exact ⟨q,raw,c,digest,here,rfl,pos,unique,text,atRaw,parsed,canonical,ref,identity,
    (Subgoals.total.agrees atRaw pos).trans hit,valid⟩

variable (v : version d = .two)
include v

theorem tagged :
    ∃ rs, (bodies p).mapM (decorate p) = some rs ∧ t.functions = rs.map strip ∧
      stream p t rs = ls ∧ Ukehi.supported p t = true := by
  have hit := table.audited
  simp only [audit,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,_,made,eq⟩ := hit
  cases eq
  have bound := (QuestionText.readIff.mp made).2.2.1
  rw [v] at bound
  simp only [bindLabels,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at bound
  obtain ⟨rs,reviewed,streamed⟩ := bound
  obtain ⟨support,_,decorated,_,_⟩ := Ukehi.admitted.mp reviewed
  have gen := table.generated
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at gen
  obtain ⟨_,fs,_,_,_,_,_,_,rfl⟩ := gen
  exact ⟨rs,decorated,Option.some.inj (fs.symm.trans (erased decorated)),streamed,support⟩

def Bound (profile : String) (base : Bytes) (rows : List Bytes)
    (d : Document) (p : Schema.Program) (t : Packet) (ls : List Ukehi.Line)
    (i : Nat) (f : Func) : Prop :=
  ∃ k qs, (bodies p)[k]? = some (f,i) ∧ d.bodies[k]? = some (i,name f.name) ∧
    tags p f = some qs ∧ t.functions[k]? = some (i,qs.map SpecQuestions.Question.obligation) ∧
    EchoProgram.picked p f = some (qs.map SpecQuestions.Question.obligation) ∧
    ∀ j q, qs[j]? = some q →
      Witnessed profile base rows d p ls (offset t k + j) (entry f qs j q)

theorem body (slot : p.fns[i]? = some f) (codeAt : f.body = some code) :
    Bound profile base rows d p t ls i f := by
  have inside : (f,i) ∈ bodies p :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot,by simp [codeAt]⟩
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨rs,decorated,same,streamed,_⟩ := tagged table v
  obtain ⟨qs,whereRow,actual⟩ := (atSlot decorated).2 k f i hit
  refine ⟨k,qs,hit,?_,actual,?_,?_,?_⟩
  · change d.inventory.bodies[k]? = _
    rw [table.printed.bound.slots,owners,List.getElem?_map,hit]
    rfl
  · rw [same,List.getElem?_map,whereRow]
    rfl
  · have eq := projection p (f,i)
    simp only [decorate,actual,Option.map_some,strip] at eq
    obtain ⟨_,ok,matched⟩ := Option.map_eq_some_iff.mp eq.symm
    cases matched
    exact ok
  · intro j q atQ
    apply line table
    rw [← streamed]
    exact exactPosition table.generated decorated hit whereRow atQ

end Receipts.PublicBodies

#print axioms Receipts.PublicBodies.line
#print axioms Receipts.PublicBodies.tagged
#print axioms Receipts.PublicBodies.body
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
