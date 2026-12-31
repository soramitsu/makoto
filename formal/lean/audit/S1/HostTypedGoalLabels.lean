import HostTypedGoalStatement

/-! Hash each regenerated source statement in its declared rule family
    using the exact prelude and definitions fields in the canonical
    ledger. No observer text or supplied theorem names enter the printer. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Files
open Schema NativeProof EvidenceReplay EvidenceWire CoreVC.Native
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Ukehi Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 16384

def goalBytes (h : Ledger) (s : String) : Bytes := (obj [
  EvidenceWire.member "definitions" (hashString h.definitions),
  EvidenceWire.member "prelude" (hashString h.prelude),
  EvidenceWire.member "rules" (match h.header.family with | .one => "1" | .two => "2"),
  EvidenceWire.member "statement" (quoted s)]).toUTF8.data.toList

def address (p : Schema.Program) (h : Ledger) (sources : List Canonical.Origin)
    (line : Ukehi.Line) : Option Bytes := do
  let s ← (Canonical.printLine p sources line).run' 0
  SHA256.tagged "goal" (goalBytes h s)

def goals (p : Schema.Program) (t : Packet) (h : Ledger) : Bool :=
  (Ofuda.labels p t h.header).any fun ls =>
    let sources := Canonical.origins p
    decide (ls.mapM (address p h sources) = some (h.header.entries.map (·.goal)))

variable {p : Schema.Program} {t : Packet} {x y : Ledger}
    {i : Nat} {ls : List Ukehi.Line} {entry : Ofuda.Entry} {line : Ukehi.Line}

theorem goalsIff : goals p t x = true ↔
    ∃ lines, Ofuda.labels p t x.header = some lines ∧
      lines.mapM (address p x (Canonical.origins p)) = some (x.header.entries.map (·.goal)) := by
  simp only [goals,Option.any_eq_true,decide_eq_true_eq]

theorem addressAt (ok : goals p t x = true) (made : Ofuda.labels p t x.header = some ls)
    (atLine : ls[i]? = some line) (pos : x.header.entries[i]? = some entry) :
    ∃ s, Canonical.statement p line = some s ∧
      SHA256.tagged "goal" (goalBytes x s) = some entry.goal := by
  obtain ⟨_,read,pass⟩ := goalsIff.mp ok
  cases Option.some.inj (made.symm.trans read)
  obtain ⟨v,loc,hit⟩ := (Discharged.indexed pass).indexed i _ atLine
  simp only [List.getElem?_map,pos,Option.map_some,Option.some.injEq] at loc
  simp only [address,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨s,written,tag⟩ := hit
  exact ⟨s,written,loc ▸ tag⟩

theorem transferGoals (ok : goals p t x = true)
    (pair : Ofuda.paired x.header y.header = true)
    (defs : x.definitions = y.definitions) (pre : x.prelude = y.prelude)
    (left : Ofuda.labels p t x.header = some ls)
    (right : Ofuda.labels p t y.header = some ls) : goals p t y = true := by
  obtain ⟨_,read,pass⟩ := goalsIff.mp ok
  cases Option.some.inj (left.symm.trans read)
  obtain ⟨_,_,_,version,entries⟩ := Ofuda.pairFacts pair
  have same : x.header.entries.map (·.goal) = y.header.entries.map (·.goal) := by
    have eq := congrArg (List.map (fun row => row.2.2.1)) entries
    simpa only [List.map_map,Function.comp_def,Ofuda.publicEntry] using eq
  have addresses : address p x = address p y := by
    funext sources item
    simp only [address,goalBytes,defs,pre,version]
  rw [same,addresses] at pass
  exact goalsIff.mpr ⟨ls,right,pass⟩

#print axioms goalsIff
#print axioms addressAt
#print axioms transferGoals
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Files
