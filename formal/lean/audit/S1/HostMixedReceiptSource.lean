import HostMixedReceiptReplay
import HostMixedPrintedRead

/-! Start with canonical Core and observer bytes. The arithmetic checker
    consumes the exact claim generated from this program, not an assertion
    of validity from an existing release theorem. This path does not need
    to assume an interpretation follows the logical declarations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts
open NativeProof EvidenceReplay

def quick (bs : Bytes) : Option Schema.Program := do
  let tree ← Raw.jsonAt (bs.length+1) bs
  guard (Windows.CoreBytes.encode (bs.length+1) tree = some (packed 24 bs))
  Schema.decode tree

theorem quickEq (bs : Bytes) : quick bs = Raw.decodeAll bs := by
  simp only [quick,Raw.decodeAll,Raw.decodeAt,packedEq]

def version (d : Document) : Profile := if d.rules = 2 then .two else .one

def audit (bs observer : Bytes) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let d ← decode observer
  let result ← read (quick bs) (version d) d.inventory d.printed
  return (d,result)

variable {bs observer base : Bytes} {d : Document} {p : Schema.Program}
    {t : Packet} {ls : List Ukehi.Line} {rows : List Bytes} {profile : String}
    {cs : List EvidenceReplay.Cert} {i : Nat} {q : Observed}

theorem audited (ok : audit bs observer = some (d,p,t,ls)) :
    (∀ other, Represents observer other ↔ other = d) ∧
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    Printed p t (version d) d.inventory ls d.printed := by
  simp only [audit,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,doc,_,made,eq⟩ := ok
  cases eq
  obtain ⟨core,gen,labels,printed⟩ := readIff.mp made
  rw [quickEq] at core
  exact ⟨canonical doc,Raw.uniqueAt core,Binding.aligned gen labels,indexed printed⟩

theorem fromRelease (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs)
    (pos : d.goals[i]? = some q) :
    ∃ raw c digest g, rows[i]? = some raw ∧ cs[i]? = some c ∧
      EvidenceRead.read raw = some c ∧ EvidenceWire.canonical c = some raw ∧
      EvidenceRead.digest (.str q.digest) = some digest ∧
      c.toExpected = ⟨profile,base,q.key.id,digest⟩ ∧
      (published t)[i]? = some g ∧ ls[i]? = some (q.key,g) ∧
      lookup ls q.key.id = [(q.key,g)] ∧ render p (q.key,g) = some q.text ∧
      (answer rows ls i = true → ∀ m, @Ukehi.Claim.valid m p g) := by
  obtain ⟨raw,c,goal,rawAt,item,parsed,canonical,goalRead,expected⟩ := receivedAt recorded pos
  obtain ⟨key,text⟩ := observedAt pos
  obtain ⟨g,_,pub,line,only,printed,exactText⟩ := (audited ok).2.2.atKey key
  cases Option.some.inj (printed.symm.trans text)
  exact ⟨raw,c,goal,g,rawAt,item,parsed,canonical,goalRead,expected,pub,line,only,exactText,
    fun yes m => answered rawAt line yes m p⟩

def Pending [Meaning] (p : Schema.Program) (rows : List Bytes)
    (d : Document) (ls : List Ukehi.Line) : Prop :=
  ∀ (i : Nat) (q : Observed), d.goals[i]? = some q → answer rows ls i = false →
    ∃ g, lookup ls q.key.id = [(q.key,g)] ∧ g.valid p

theorem remaining [Meaning] (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) :
    Ordered p t ↔ Pending p rows d ls ∧ ∀ g ∈ extra t, g.Valid p := by
  rw [(audited ok).2.2.bound.ordered]
  refine and_congr_left fun _ => ⟨?_,?_⟩
  · intro yes i q pos _
    exact yes q.key (List.mem_of_getElem? (observedAt pos).1)
  intro rest k mem
  obtain ⟨q,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp inside
  cases res : answer rows ls j with
  | false => exact rest _ _ here res
  | true =>
    obtain ⟨_,_,_,g,_,_,_,_,_,_,_,_,unique,_,valid⟩ := fromRelease ok recorded here
    exact ⟨g,unique,valid res inferInstance⟩

theorem services [Meaning] (ok : audit bs observer = some (d,p,t,ls))
    (recorded : receive d profile base rows = some cs) (v : version d = .two) :
    Ordered p t ↔ Pending p rows d ls := by
  rw [remaining ok recorded,(audited ok).2.2.bound.external v]
  simp

end Receipts

#print axioms Receipts.quickEq
#print axioms Receipts.audited
#print axioms Receipts.fromRelease
#print axioms Receipts.remaining
#print axioms Receipts.services
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
