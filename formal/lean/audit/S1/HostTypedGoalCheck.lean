import HostTypedGoalLabels

/-! A standalone companion to the scheduler and evidence passes. Hash
    the statements once and transfer the equal public commitments to
    the other target by equality of the ordered entries. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Files
open Schema NativeProof EvidenceReplay EvidenceWire CoreVC.Native
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Ukehi Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 16384

def goalCheck (bs xf yf : Bytes) : Option (Schema.Program × Packet × Ledger × Ledger) := do
  let p ← Raw.decodeAll bs
  let t ← generate p
  let x ← decode xf
  let y ← decode yf
  guard (Ofuda.paired x.header y.header &&
    decide (x.definitions = y.definitions ∧ x.prelude = y.prelude))
  guard (goals p t x)
  return (p,t,x,y)

variable {p : Schema.Program} {t : Packet} {x y : Ledger} {bs xf yf : Bytes}

theorem goalCheckIff :
    goalCheck bs xf yf = some (p,t,x,y) ↔
    Raw.decodeAll bs = some p ∧ generate p = some t ∧ decode xf = some x ∧ decode yf = some y ∧
    Ofuda.paired x.header y.header = true ∧ x.definitions = y.definitions ∧
    x.prelude = y.prelude ∧ goals p t x = true := by
  simp only [goalCheck,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Static.guarded,
    Bool.and_eq_true,decide_eq_true_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,input,_,made,_,a,_,b,_,⟨pair,defs,pre⟩,_,ok,rfl,rfl,rfl,rfl⟩
    exact ⟨input,made,a,b,pair,defs,pre,ok⟩
  rintro ⟨input,made,a,b,pair,defs,pre,ok⟩
  exact ⟨_,input,_,made,_,a,_,b,(),⟨pair,defs,pre⟩,(),ok,rfl,rfl,rfl,rfl⟩

theorem checkedGoals (ok : goalCheck bs xf yf = some (p,t,x,y)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ other, Represents xf other ↔ other = x) ∧ (∀ other, Represents yf other ↔ other = y) ∧
    goals p t x = true ∧ goals p t y = true := by
  obtain ⟨input,_,a,b,pair,defs,pre,pass⟩ := goalCheckIff.mp ok
  obtain ⟨ls,left,_⟩ := goalsIff.mp pass
  obtain ⟨_,_,pkg,version,entries⟩ := Ofuda.pairFacts pair
  have same : x.header.entries.map (fun r => (r.id,r.cls)) =
      y.header.entries.map (fun r => (r.id,r.cls)) := by
    have eq := congrArg (List.map (fun r => (r.1,r.2.1))) entries
    simpa only [List.map_map,Function.comp_def,Ofuda.publicEntry] using eq
  have right : Ofuda.labels p t y.header = some ls := by
    simpa only [Ofuda.labels,pkg,version,same] using left
  exact ⟨Raw.uniqueAt input,(Files.unique a).1,(Files.unique b).1,pass,
    transferGoals pass pair defs pre left right⟩

#print axioms goalCheckIff
#print axioms checkedGoals
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Files
