import HostFlowDynamicOfuda

/-! Build the identifier inventory from the source. Apply the
    profile-specific grammar checks before aligning it to the
    Ofuda and to the canonical certificates. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Generated.Ofuda
open NativeProof EvidenceReplay CoreJson

def suggest (p : Schema.Program) (t : Packet) (family : Binding.Profile) :
    Option Ukehi.Inventory := do
  let id ← p.entry
  match family with
  | .one => return Discharged.expected p t id
  | .two => return inventory p t (← (bodies p).mapM (decorate p)) id

def labels (p : Schema.Program) (t : Packet) (h : Header) : Option (List Line) := do
  guard (p.package == h.package)
  let seen ← suggest p t h.family
  let ls ← bindLabels p t seen h.family
  guard (decide (seen.goals.map (fun k => (k.id,k.cls)) = h.entries.map (fun r => (r.id,r.cls))))
  return ls

def headers (h : Header) (rows : List Bytes) : Bool :=
  (rows.mapM EvidenceRead.read).any fun cs =>
    decide (cs.map Cert.toExpected = h.entries.map h.ask)

def verify (bs file : Bytes) (rows : List Bytes) (depth budget : Nat) :
    Option (Schema.Program × Packet × List Nat × Header × List Line) := do
  let h ← decode file
  guard (headers h rows)
  let (p,t,ids) ← Automatic.check bs depth budget
  let ls ← labels p t h
  guard (rowsPass p h.profile h.base rows (published t))
  return (p,t,ids,h,ls)

variable {p : Schema.Program} {t : Packet} {bs file : Bytes} {rows : List Bytes}
    {ids : List Nat} {depth budget : Nat} {h : Header} {ls : List Line}

theorem verified : verify bs file rows depth budget = some (p,t,ids,h,ls) ↔
    decode file = some h ∧ headers h rows = true ∧ labels p t h = some ls ∧
    Automatic.replay bs h.profile h.base rows depth budget = some (p,t,ids) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Automatic.rechecked]
  constructor
  · rintro ⟨_,input,_,wire,_,_,_,checked,_,bound,_,hit,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨input,wire,bound,checked,hit⟩
  exact fun ⟨input,wire,bound,checked,hit⟩ =>
    ⟨_,input,(),wire,_,_,_,checked,_,bound,(),hit,rfl,rfl,rfl,rfl,rfl⟩

theorem bound (gen : generate p = some t) (ok : labels p t h = some ls) :
    p.package = h.package ∧
    (∃ seen, suggest p t h.family = some seen ∧ Aligned p t h.family seen ls) ∧
    ls.map (fun line => (line.1.id,line.1.cls)) = h.entries.map (fun r => (r.id,r.cls)) := by
  simp only [labels,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨_,same,seen,auto,_,got,_,agree,rfl⟩ := ok
  have a := aligned gen got
  exact ⟨same,⟨_,auto,a⟩,by rw [← agree,← a.labels,List.map_map];rfl⟩

#print axioms verified
#print axioms bound
end Generated.Ofuda
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
