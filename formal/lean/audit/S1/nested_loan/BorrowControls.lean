import BorrowCoverage

/-! Falsification uses the independent interpreter, without consulting
the admission pass. The extra forwarding frame exercises a moved vector
and reborrowing across two simultaneous call boundaries. -/
namespace Makoto.S1.Loans.Nested.Borrow
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768

theorem reject {d : World} {i : Nat} {f : Proc} {s : Frame}
    (lookup : d.lookup i = some f) (start : Starts d f s)
    (fails : ∀ n, interpret d (fun _ ls => ls) n i s = none) :
    ¬ AllGoals (strict d) := by
  intro all
  have pre : ((strict d).lookup i).pre (some s) := by
    simp only [strict,lookup]
    exact ⟨_,rfl,start⟩
  obtain ⟨_,u,v,g,_,_,post⟩ :=
    (Makoto.S1.sound all).total i _ pre (by simp [strict,lookup,function])
  simp only [strict,lookup,function] at post
  obtain ⟨_,_,eq,_,_,result⟩ := post
  cases eq
  obtain ⟨depth,replay⟩ := result.trace.replay
  have complete := replay depth (Nat.le_refl _) (fun _ ls => ls) (fun _ _ => .refl _)
  rw [fails] at complete
  contradiction

namespace Example
open Fixture

def sample : Row := ⟨0,1,2,3,4,5,6⟩

theorem noOverlap : ¬ AllGoals (strict ((model false 2 1).world id)) := by
  apply reject (i := 6) (f := caller 2 1) rfl (start false 2 1 sample sample)
  intro n
  cases n <;> rfl

theorem noPastEnd : ¬ AllGoals (strict ((model false 2 6).world id)) := by
  apply reject (i := 6) (f := caller 2 6) rfl (start false 2 6 sample sample)
  intro n
  cases n <;> rfl

theorem noEmpty : ¬ AllGoals (strict ((model true 0 2).world id)) := by
  apply reject (i := 6) (f := caller 0 2) rfl (start true 0 2 sample sample)
  intro n
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

def forwarded : Proc := {caller 2 2 with
  slots := (caller 2 2).slots ++ [slot (.Vec u8)]
  parameters := [0,6]}

def send : Mixed.Plan :=
  ⟨6,none,[(6,.move 1)],[param 0 true],[]⟩

def relay : Proc :=
  ⟨[slot (.Struct 1),slot (.Vec u8)],[param 0 true],[0,1],[],[],some (0,send)⟩

def three : World where
  types := types
  lookup
    | 5 => some (helper true)
    | 6 => some forwarded
    | 7 => some relay
    | _ => none
  rank := id

def before (x y : Row) : Frame := setSlot (input x y) 1 (some (.vector [] 8))

theorem relayStart (x y : Row) : Starts three relay (before x y) := by
  refine ⟨?_,?_,?_,by simp [relay]⟩
  · intro i ty v decl haveV
    match i with
    | 0 =>
      cases decl
      cases haveV
      exact (start true 2 2 x y).valid 0 (.Struct 1) _ rfl rfl
    | 1 =>
      cases decl
      cases haveV
      exact .vector (by decide) (by simp)
    | _+2 => contradiction
  · intro i mem
    simp [relay] at mem
    rcases mem with rfl|rfl <;> exact ⟨_,rfl⟩
  · intro i off
    match i with
    | 0 | 1 => simp [relay] at off
    | _+2 => rfl

theorem relayProof (x y : Row) :
    ∃ t, Result three 7 relay (before x y) t ∧ t 0 = some (output true x y) ∧ t 1 = none ∧
      ∀ order, Permutes order → ∃ depth, ∀ n ≥ depth,
        interpret three order n 7 (before x y) = some t := by
  obtain ⟨_,t,result,_,_,replay,_⟩ := conclude (d := three) (i := 7) (f := relay)
    rfl ⟨relayStart x y,3,rfl⟩
  let canonical : Order := fun _ xs => xs
  have ready : ∃ u, interpret three canonical 3 7 (before x y) = some u ∧
      u 0 = some (output true x y) ∧ u 1 = none := by
    refine ⟨(interpret three canonical 3 7 (before x y)).getD (fun _ => none),rfl,rfl,rfl⟩
  obtain ⟨u,ran,payload,gone⟩ := ready
  cases result.trace.exact (fun _ _ => .refl _) ran
  obtain ⟨depth,proof⟩ := replay
  exact ⟨_,result,payload,gone,fun order perm => ⟨_,fun n h => proof n h order perm⟩⟩

theorem noSharedWrite (x y : Row) :
    pass {three with lookup := fun k =>
      if k == 7 then some {relay with formals := [param 0 false]} else three.lookup k}
      3 7 (before x y) = false := by rfl

theorem noMoveBorrow (x y : Row) :
    pass {three with lookup := fun k =>
      if k == 7 then some {relay with formals := [param 0 true,param 1 true]} else three.lookup k}
      3 7 (before x y) = false := by rfl

theorem noWrongType :
    put types (helper true).slots (helper true).formals
      (helperArgs [] [] 1 2) ⟨1,[]⟩ (usize 3) = none := by rfl

theorem noResize :
    put types (helper true).slots (helper true).formals
      (helperArgs [byte 1] [byte 1,byte 2] 1 2) ⟨0,[]⟩ (.copy 3) = none := by rfl

theorem noSharedAssignment :
    put types (helper true).slots (helper true).formals
      (helperArgs [byte 1] [byte 2] 1 2) ⟨3,[]⟩ (.copy 0) = none := by rfl

end Example
end Makoto.S1.Loans.Nested.Borrow
