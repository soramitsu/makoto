import HostCellPrefixMissing

/-! The continuation now covers all admitted positive first replies,
    including a full buffer without a delimiter. No caller clock, reply
    bound or parser result is supplied as an extra assumption. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def Ending (p : Schema.Program) (f sender : Func) (w : Start) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (t : Store) (q : Positive.Suspended) : Prop :=
  (10 ∉ Positive.prefixBytes w ∧ Missing p w body inner t q) ∨
  (10 ∈ Positive.prefixBytes w ∧ action p q = .fault .limit ∧
    (Complete.Limited p f w body inner t q ∨
      ∃ r, Complete.SentTo p f sender w body inner t q r ∧
        Delivered p sender body inner w t q r ∧ End p r))

variable {p : Schema.Program} {f frame sender : Func} {w v z child : Start} {t : Store}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {code : Raw.Block} {q : Positive.Suspended}
    {bs : List UInt8} {chain : Chain} {next : Span} {sp : EchoFrameCall.Spans} {a : Table}


theorem ending (inspected : Decision.inspect bs = some (p,chain)) (ok : verified p = true)
    (point : EchoHandoff.Bridge p f frame sender body next sp inner)
    (d : Child.Dispatch p f body z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (entry : Positive.Entry p w body frame inner code t q) :
    Ending p f sender w body inner t q ∧ Faults p q := by
  simp only [verified,Minimum.verified,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨nested,basic⟩,guarded⟩,buffer⟩,shape⟩ := ok
  obtain ⟨localOK,parse,_⟩ := Complete.verified inspected (Bool.and_eq_true_iff.mp nested).1
  have same := (Decision.inspectSound inspected).1
  have parserOK := Parser.resumes same parse localOK d read entry
  by_cases hit : 10 ∈ Positive.prefixBytes w
  · have matchesAction := complete read hit parserOK
    rcases Complete.classified point same parse localOK d read entry hit with
      ⟨limited,stop⟩|⟨r,call,serve⟩
    · have fault := matchesAction.trans (stop _)
      exact ⟨.inr ⟨hit,fault,.inl limited⟩,failed fault⟩
    · have done := delivered inspected nested d read call
      have halt := cutoff basic guarded entry hit call (continued inspected nested call done)
      have fault := matchesAction.trans ((serve _).trans (recordStops p r halt.1))
      exact ⟨.inr ⟨hit,fault,.inr ⟨r,call,done,halt⟩⟩,failed fault⟩
  · obtain ⟨dry,stop⟩ := missing point buffer shape d read entry hit parserOK
    exact ⟨.inl ⟨hit,dry⟩,stop⟩

theorem noRoom (read : Positive.Read w t) (out : Ending p f sender w body inner t q)
    (full : Positive.used w = 4096) (miss : 10 ∉ Positive.prefixBytes w) :
    Parser.length w = EchoBuffer.overflow ∧ Long p w body inner t q := by
  have len := (Positive.bytes read).1
  have absent : ¬ (Positive.prefixBytes w).idxOf 10 < (Positive.prefixBytes w).length :=
    fun h => miss (List.idxOf_lt_length_iff.mp h)
  have total : Parser.length w = EchoBuffer.overflow := by
    rw [len,full] at absent
    simp [Parser.length,EchoFrameInput.expected,len,full,absent,EchoBuffer.overflow]
  rcases out with ⟨_,long|⟨v,short,_⟩⟩|⟨yes,_⟩
  · exact ⟨total,long⟩
  · have zero := short.2.2.1
    rw [total] at zero
    contradiction
  · exact (miss yes).elim

#print axioms ending
#print axioms noRoom
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
