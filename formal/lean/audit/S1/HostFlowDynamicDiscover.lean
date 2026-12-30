import HostFlowDynamicPartition
import HostTaskEdges

/-! Propose ordinary groups and paths from the decoded call graph.
    This search has no role in soundness. All groups are rechecked by
    validGroups. An unsupported path leaves the root among the tasks. -/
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

namespace Search

def prune (p : Schema.Program) (pairs : Bool) (ids : List Nat) :=
  let q := Subset.program p ids.contains
  ids.filter fun i => q.fns[i]?.any fun f =>
    Calls.function handed q f && (equalRows p q f || (pairs && Pairs.pair p q f))

def shrink (p : Schema.Program) (pairs : Bool) : Nat → List Nat → List Nat
  | 0,ids => ids
  | n+1,ids =>
    let rest := prune p pairs ids
    if rest == ids then ids else shrink p pairs n rest

/-- Follow internal edges one level at a time. Visit each function
    once, with ties in reverse declaration order. -/
def children (p : Schema.Program) (front openSlots : List Nat) :=
  let targets := front.flatMap fun i => (p.fns[i]?.toList.flatMap edges).map Link.target
  openSlots.filter targets.contains

def walk (p : Schema.Program) : Nat → List Nat → List Nat → List Nat
  | 0,_,_ => []
  | n+1,front,openSlots =>
    let here := children p front openSlots
    if here.isEmpty then []
    else here ++ walk p n here (openSlots.filter fun j => !here.contains j)

def propose (p : Schema.Program) (ordinary composed : Parts) (ids : List Nat) : Chain.Paths :=
  ids.filterMap fun i =>
    if CallsToLeaf.pending p (ordinary ++ composed) i then
      let path := walk p ids.length [i] (ids.reverse.erase i)
      if !path.isEmpty && Chain.supported p i path then some (i,path) else none
    else none

end Search

def discover (p : Schema.Program) : Plan :=
  let ids := slotsOf p
  let ordinary := [Search.shrink p false ids.length ids]
  let composed := [Search.shrink p true ids.length ids]
  ⟨ordinary,composed,Search.propose p ordinary composed ids⟩

/-- The search can fail or leave any number of tasks open.
    Even for an empty task list, recheck its proposed groups. -/
def inspect (p : Schema.Program) : Option (List Nat) := do
  let plan := discover p
  guard (validGroups p plan)
  return tasks p plan

theorem discovered {p : Schema.Program} {ids : List Nat} {bs observer base : List UInt8}
    {d : Document} {t : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {drivers : Drivers}
    (verified : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (two : Receipts.version d = .two) (ok : inspect p = some ids) :
    Pending p ids drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,yes,rfl⟩ := ok
  exact receipt verified two yes

#print axioms discovered
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
