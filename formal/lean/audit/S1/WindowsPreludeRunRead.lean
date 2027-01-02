import WindowsPreludeRunScript

/-! Recover the entire consumed tape, including each ordinary step
    before the launch, from a play which read an allocation bit.
    Returning before the first spawn fails this premise. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Invocation (Denial Final)

variable {k : Nat} {early : Tape} {r : JoinResults} {no : Denial} {p : Schema.Program}
    {s : System Raw.Window Raw.Full.Value} {g : Bool} {d : Draws.Choice Raw.Full.Value}

variable {b : Raw.Budget} {c : Codes Raw.Full.Value} {fuel n : Nat}
    {alloc : Nat → Bool} {z : Final}

theorem nextPlay (ok : Draws.play Raw.machine p b c fuel (script k early r no) s alloc n = some z)
    (used : z.bits ≠ []) :
    s.pool.stop = .live ∧ ∃ m d y,
      Draws.pick Raw.machine p s (script k early r no) (alloc n) = some d ∧
      Draws.play Raw.machine p b c m d.rest (tick Raw.machine p b c s d.answer) alloc
        (n + d.bit.toList.length) = some y ∧ z = Draws.prepend s.pool.current.id d.bit y := by
  rw [Draws.play.eq_def] at ok
  simp only at ok
  cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
  case returned => cases Option.some.inj ok; exact (used rfl).elim
  cases fuel with
  | zero => contradiction
  | succ m =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
    obtain ⟨d,hit,y,played,rfl⟩ := ok
    exact ⟨rfl,m,d,y,hit,played,rfl⟩

theorem launchRead (ok : Draws.play Raw.machine p b c fuel (script k early r no) s alloc n = some z)
    (single : s.pool.stop = .live → Alone s.pool) (used : z.bits ≠ []) :
    z.bits = [alloc n] ∧ ∃ xs rest ids,
      z.order = List.replicate early.length 1 ++ ids ∧ z.rest = Draws.pack rest ∧
      Explore.Route Raw.machine p b c s z.order xs z.state ∧
      Explore.Reads (typedTape k early r no (alloc n)) z.order xs rest := by
  induction early generalizing s fuel z with
  | nil =>
    obtain ⟨live,_,d,y,hit,ran,rfl⟩ := nextPlay ok used
    have one := single live
    cases pickedFork one hit
    obtain ⟨empty,xs,rest,last,path,read⟩ := Draws.playedPlain ran
    refine ⟨congrArg (List.cons (alloc n)) empty,request (alloc n)::xs,rest,_,rfl,
      last,.step live path,?_⟩
    have base : typedTape k [] r no (alloc n) = Pauses.typedTape k r no (alloc n) := by
      funext i
      simp [typedTape]
    simp only [base,Draws.prepend,one.1]
    exact .cons rfl read
  | cons a early ih =>
    obtain ⟨live,_,d,y,hit,ran,rfl⟩ := nextPlay ok used
    have one := single live
    obtain ⟨noSpawn,rfl⟩ := pickedStep one hit
    obtain ⟨bits,xs,rest,ids,order,last,path,read⟩ := ih ran (one.tick noSpawn) used
    refine ⟨bits,a::xs,rest,ids,?_,last,.step live path,?_⟩
    · simp only [Draws.prepend,one.1,order,List.length_cons,List.replicate_succ,List.cons_append]
    · simp only [Draws.prepend,one.1]
      exact .cons rfl (by rw [consume]; exact read)

#print axioms nextPlay
#print axioms launchRead
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
