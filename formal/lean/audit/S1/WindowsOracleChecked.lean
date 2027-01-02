import WindowsOraclePlay

/-! At a live cut, require a script for the current task. Check every
    allocation answer and every scheduler successor. The input script
    supplies the non-allocation operands on each reached path. -/
namespace Makoto.S1.Cooperative.Network.Draws
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {s : System C V} {data : Inputs V}
    {fuel : Nat} {leaves : List (Leaf C V)}

def tree (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (c : Codes V) :
    Nat → Inputs V → System C V → Option (List (Leaf C V))
  | n,data,s =>
    match s.pool.stop with
    | .returned _ => some [⟨s,data,[],[]⟩]
    | .live =>
      match n with
      | 0 => none
      | m+1 => do
        let options := choices cur p s data
        guard (!options.isEmpty)
        Explore.gather (fun (d : Choice V) => do
          let outs ← Explore.gather (tree cur p b c m d.rest)
            (Explore.successors cur p b c s d.answer)
          return outs.map (prepend s.pool.current.id d.bit)) options
    | _ => none

def verify (bs : List UInt8) (depth : Nat) (b : Raw.Budget)
    (c : Codes V) (fuel : Nat) (data : Inputs V) : Option (List (Leaf Raw.Window V)) := do
  let p ← Raw.decodeAll bs
  let i ← p.entry
  guard (Registry.checks p depth && Registry.defined p i)
  tree Raw.machine p b c fuel data (initial Raw.machine p i 0)

theorem descend (live : s.pool.stop = .live)
    (ok : tree cur p b c (fuel+1) data (Explore.hide s) = some leaves)
    (value : Bool) :
    ∃ d, pick cur p s data value = some d ∧
      ∃ more, tree cur p b c fuel d.rest (Explore.hide (tick cur p b c s d.answer)) = some more ∧
        ∀ z ∈ more, prepend s.pool.current.id d.bit z ∈ leaves := by
  rw [tree,show (Explore.hide s).pool.stop = .live from live] at ok
  simp only [hideChoices,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Calls.guarded,
    Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  obtain ⟨_,nonempty,all⟩ := ok
  obtain ⟨d,pickedAt⟩ := available nonempty value
  obtain ⟨_,kids,keep⟩ := Explore.gathered all (picked pickedAt).1
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at kids
  obtain ⟨_,every,rfl⟩ := kids
  obtain ⟨more,next,retain⟩ := Explore.gathered every (Explore.tick_mem cur p b c s d.answer)
  exact ⟨d,pickedAt,more,next,fun z mem =>
    keep _ (List.mem_map.mpr ⟨z,retain z mem,rfl⟩)⟩

#print axioms descend
end Makoto.S1.Cooperative.Network.Draws
