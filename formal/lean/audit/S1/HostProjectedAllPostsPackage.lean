import HostProjectedAllPostsRun

/-! All postconditions from a semantically valid packet. Keep the exact prefix
    route distinct from the field rule, which reads values from the
    caller and the last store. A transcript can additionally identify
    positions but is never a premise of the execution theorem. -/
namespace Makoto.S1.HostReserve.Projected.AllPosts
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}
    {ids : List Nat} {t : Packet} {fid : Nat} {table : Goal.WindowsMeaning.Table}
open Goal.WindowsMeaning Goal.Carriers Goal.Carriers.Live
open Cooperative.Network

def Every (bytes : List UInt8) (p : Schema.Program) (t : Packet) (ids : List Nat) :=
  ∀ i f, p.fns[i]? = some f → f.body.isSome = true → f.ensures ≠ [] →
    i ∉ ids ∧ ∃ row, (i,row) ∈ t.functions ∧ EchoProgram.picked p f = some row ∧
      Public p t (Discharged.publicBody (i,row)) ∧
      ((∃ gs, Goal.contract p f = some gs ∧
          (Discharged.publicBody (i,row)).take gs.length = gs ∧ Public p t gs ∧
          ∀ m, Goal.Follows p m → @OptionCases.Runs m bytes p i f) ∨
       (∀ m, Goal.Follows p m → @Fields.Runs m bytes p i f))

theorem Judgment.package (ok : Judgment bytes p t ids fid table) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    p.entry = some fid ∧ generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    Goal.Carriers.Live.Complete p t ∧ Every bytes p t ids := by
  obtain ⟨accepted,all⟩ := ok
  obtain ⟨same,entry,made,model,proofs,_,_,_,roots,_⟩ := Established.package accepted
  refine ⟨(OptionCases.decoded roots).1,same,entry,made,model,proofs,?_⟩
  intro j g idx body post
  obtain ⟨free,ret,selection⟩ := reached all idx body post
  obtain ⟨row,mem,pick,claims⟩ := stream accepted idx body
  obtain ⟨code,present⟩ := Option.isSome_iff_exists.mp body
  refine ⟨free,row,mem,pick,claims,?_⟩
  rcases selection with ⟨plain,gs,questions⟩ | ⟨typed,fields⟩
  · obtain ⟨emit,decl,span,valid⟩ := prefixRows pick claims questions
    have evidence : OptionCases.Evidence bytes p g gs := ⟨emit,ret,plain,_,_,roots⟩
    exact .inl ⟨gs,decl,span,valid,fun m law =>
      guardedRun accepted free idx present law evidence (valid.2 m law)⟩
  exact .inr fun _ law => projectedRun accepted free idx present law ret typed fields

theorem comparison {q : Schema.Program} {u : Packet}
    {d : QuestionText.Document} {ls : List Ukehi.Line}
    (ok : Judgment bytes p t ids fid table)
    (observerOK : QuestionText.pair bytes observer r = some (d,q,u,ls)) :
    q = p ∧ u = t ∧ (∀ doc, QuestionText.Represents observer doc ↔ doc = d) ∧
    ∀ i f, p.fns[i]? = some f → f.body.isSome = true →
      ∃ row, (i,row) ∈ t.functions ∧ EchoProgram.picked p f = some row ∧
        Public p t (Discharged.publicBody (i,row)) ∧
        Duty.Position p f d ls (Discharged.publicBody (i,row)) := by
  obtain ⟨unique,source⟩ := QuestionText.certified observerOK
  obtain ⟨dec,_,_,made,_⟩ := Judgment.package ok
  have same : q = p := Option.some.inj (source.decoded.symm.trans dec)
  subst q
  have read := (QuestionText.verified.mp (QuestionText.paired.mp observerOK).2).2.2.1
  refine ⟨rfl,Option.some.inj (read.symm.trans made),unique,?_⟩
  intro j g idx body
  obtain ⟨row,mem,pick,claims⟩ := stream ok.1 idx body
  obtain ⟨_,gen,whereAt⟩ := Fields.positioned observerOK idx body
  cases gen.symm.trans pick
  exact ⟨_,mem,pick,claims,whereAt⟩

theorem package (ok : verify bytes = some (p,t,ids,fid,table)) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    p.entry = some fid ∧ generate p = some t ∧ (∃ m, Goal.Follows p m) ∧
    Goal.Carriers.Live.Complete p t ∧ Every bytes p t ids :=
  Judgment.package (judgment ok)

#print axioms Judgment.package
#print axioms package
#print axioms comparison
end Makoto.S1.HostReserve.Projected.AllPosts
