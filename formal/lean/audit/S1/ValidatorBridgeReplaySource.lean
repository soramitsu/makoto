import ValidatorBridgeReplay

/-! The claimed report can come from an untrusted observer. No JSON
    parser is used to choose obligations. Re-encode the ordered
    observations and compare all bytes, including record boundaries. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Replay
open Schema Raw Raw.Full Interprocedural
open Lean (Json toJson)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

private def projection : Schema.Proj → Json
  | .Index i => Json.mkObj [("Index",toJson i)]
  | .Range l r => Json.mkObj [("Range",toJson [l,r])]
  | .Variant i => Json.mkObj [("Variant",toJson i)]
  | .Field i => Json.mkObj [("Field",toJson i)]
  | .Deref => toJson "Deref"

private def pairs {α : Type} [Lean.ToJson α] (xs : List (Schema.Place × α)) := toJson (xs.map fun (p,z) =>
  Json.arr #[Json.mkObj [("local",toJson p.localId),("proj",toJson (p.proj.map projection))],toJson z])

private def fields (x : Flow.Init) : Json :=
  Json.arr #[toJson x.whole,toJson x.maybe,pairs x.holes,pairs x.variants,pairs x.lengths]

def lines (name : String) (frame : Frame) : List String :=
  let line (d : Nat) (site : Option Nat) (x : Option Flow.Init) :=
    (Json.arr #[toJson name,toJson frame.slot,toJson d,toJson site,toJson (x.map fields)]).compress ++ "\n"
  line 0 none (some frame.first) :: frame.exits.map fun ((d,site),v) => line d (some site) v

def render (p : Schema.Program) (frames : List Frame) : Array UInt8 :=
  (String.join (frames.flatMap (lines p.package))).toUTF8.data

/-- A selected entry set must be nonempty and duplicate free. Whole
    mode requires every executable body in the decoded input. -/
def replay (bs : List UInt8) (n : Nat) (scope : Scope) (whole : Bool) (claim : Array UInt8) :
    Option (Schema.Program × List Frame) := do
  let p ← Goal.Subset.readCore bs
  let ids := entries p scope
  guard (!ids.isEmpty && decide ids.Nodup)
  guard (!whole || (bodies p).all ids.contains)
  let frames ← ids.mapM (examine p n scope)
  guard (claim == render p frames)
  return (p,frames)

variable {bs : List UInt8} {n : Nat} {scope : Scope} {whole : Bool}
    {claim : Array UInt8} {p : Schema.Program} {frames : List Frame}

theorem restored (ok : replay bs n scope whole claim = some (p,frames)) :
    verify bs n scope whole = some p ∧
    claim = render p frames ∧
    frames.map Frame.slot = entries p scope ∧
    (frames.map Frame.slot).Nodup ∧
    ∀ x ∈ frames, examine p n scope x.slot = some x := by
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    beq_iff_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,shape,_,full,_,trace,_,eq,rfl,rfl⟩ := ok
  obtain ⟨slots,items⟩ := indexed trace
  refine ⟨?_,eq,slots,?_,items⟩
  · simp only [verify,read,accepted shape trace,full,Bool.and_self,guard,
      ↓reduceIte,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rw [slots]
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp shape).2

/-- Every selected frame is bound to one original body. The conclusion
    uses the ordinary or host execution contract for the selected route. -/
theorem source (ok : replay bs n scope whole claim = some (p,frames)) :
    (∀ q, Represents bs q ↔ q = p) ∧
    claim = render p frames ∧ frames.map Frame.slot = entries p scope ∧
    frames ≠ [] ∧ (frames.map Frame.slot).Nodup ∧ Closed p scope ∧
    (whole = true → ∀ j ∈ bodies p, j ∈ frames.map Frame.slot) ∧
    ∀ x ∈ frames, ∃ f code, p.fns[x.slot]? = some f ∧ f.body = some code ∧
      Interprocedural.Safe p x.slot f scope ∧
      Nested.report p f ((rule scope).action p f) (Nested.marked p f (rule scope)) n code =
        some (x.first,x.exits) := by
  obtain ⟨check,eq,slots,distinct,items⟩ := restored ok
  obtain ⟨unique,nonempty,closed,full,safe⟩ := verified check
  refine ⟨unique,eq,slots,?_,distinct,closed,?_,?_⟩
  · intro zero
    exact nonempty (slots.symm.trans (by rw [zero]; rfl))
  · rw [slots]; exact full
  intro x mem
  obtain ⟨_,f,code,index,body,_,proof⟩ := passed (items x mem)
  have present : x.slot ∈ entries p scope := slots ▸ List.mem_map_of_mem mem
  obtain ⟨g,find,_,valid⟩ := safe x.slot present
  rw [index] at find
  cases find
  exact ⟨f,code,index,body,valid,proof⟩

/-- No assertion about the report or the original validator is needed
    as a premise for the safety of an arbitrary executable body. -/
theorem allBodies (ok : replay bs n scope true claim = some (p,frames))
    {i : Nat} {f : Func} {code : Block} (index : p.fns[i]? = some f) (body : f.body = some code) :
    Interprocedural.Safe p i f scope := by
  obtain ⟨_,_,_,full,safe⟩ := verified (restored ok).1
  obtain ⟨g,find,_,valid⟩ := safe i (full rfl i (bodySlot.mpr ⟨f,code,index,body⟩))
  rw [index] at find
  cases find
  exact valid

#print axioms restored
#print axioms source
#print axioms allBodies
end Makoto.S1.ValidatorBridge.Flow.Joins.Replay
