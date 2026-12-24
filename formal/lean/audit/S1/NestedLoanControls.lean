import NestedLoanTyped

/-! Controls exercise dynamic index slots above and below record fields,
a mutable vector coerced to a slice, a shared element, two coexisting
vector capacities, a moved by-value operand and a result destination. -/
namespace Makoto.S1.Loans.Nested.Controls

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def byte (n : Int) := Value.num .u8 n
private def record (x y z : Int) := Value.record 7 [
  .vector [byte x,byte y,byte 3] 8,.vector [byte z] 10]
private def caller : Frame
  | 0 => some (.vector [record 1 2 3] 9)
  | 1 | 4 => some (.num .usize 0)
  | 2 => some (.num .usize 1)
  | 3 => some (.num .usize 2)
  | 5 => some (.num .usize 3)
  | 6 => some (.vector [] 4)
  | _ => none

private def blank : Frame := fun _ => none
private def window : Loan := ⟨0,⟨0,[.index 1,.field 0,.range 1 2]⟩,true,true⟩
private def element : Loan := ⟨1,⟨0,[.index 1,.field 0,.index 2]⟩,true,false⟩
private def whole : Loan := ⟨2,⟨0,[.index 1,.field 1]⟩,true,true⟩
private def shared : Loan := ⟨3,⟨0,[.index 1,.field 0,.index 3]⟩,false,false⟩
private def plan : Mixed.Plan :=
  ⟨8,some 7,[(4,.move 6)],[window,shared,element,whole],[]⟩
private def args := (Mixed.prepare caller plan).getD (blank,blank)
private def out : Frame
  | 0 => some (.array [byte 8])
  | 1 => some (byte 9)
  | 2 => some (.array [byte 10])
  | _ => none

theorem prepared :
    Mixed.prepare caller plan = some args ∧ args.1 6 = none ∧
    args.2 4 = some (.vector [] 4) ∧ args.2 3 = some (byte 3) := ⟨rfl,rfl,rfl,rfl⟩

theorem replies : Replies plan.loans args.2 out := by
  intro l mem
  simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨.index (.field .range),fun _ => ⟨.array [byte 1],.array [byte 8],rfl,rfl,rfl,?_⟩⟩
    intro _ h; cases h; exact ⟨_,rfl,rfl⟩
  · exact ⟨.index (.field (.index .here)),fun ex => nomatch ex⟩
  · refine ⟨.index (.field (.index .here)),fun _ => ⟨byte 2,byte 9,rfl,rfl,rfl,?_⟩⟩
    intro _ h; contradiction
  · refine ⟨.index (.field .here),fun _ => ⟨.array [byte 3],.array [byte 10],rfl,rfl,rfl,?_⟩⟩
    intro _ h; cases h; exact ⟨_,rfl,rfl⟩

theorem capacities {gs : List Loan} (perm : plan.loans.Perm gs) :
    ∃ t, Mixed.finish {plan with loans := gs} args.1 out (byte 42) = some t ∧
      t 0 = some (.vector [record 8 9 10] 9) ∧ t 6 = none ∧ t 7 = some (byte 42) ∧
      read t shared = some (byte 3) := by
  obtain ⟨t,h⟩ := finish prepared.1 replies (byte 42)
  refine ⟨_,h.orders gs perm,?_⟩
  have original : Mixed.finish plan args.1 out (byte 42) = some (Mixed.result plan t (byte 42)) :=
    h.orders plan.loans (.refl _)
  rw [← show (Mixed.finish plan args.1 out (byte 42)).getD blank =
    Mixed.result plan t (byte 42) from by rw [original]; rfl]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem sameIndex :
    snapshot caller blank [element,⟨2,⟨0,[.index 4,.field 0,.index 2]⟩,true,false⟩] = none := rfl

theorem prefixConflict :
    snapshot caller blank [shared,⟨2,⟨0,[.index 1,.field 0]⟩,true,false⟩] = none := rfl

theorem unstableIndex :
    snapshot caller blank [window,⟨2,⟨1,[]⟩,true,false⟩] = none := rfl

theorem reversed :
    snapshot caller blank [⟨0,⟨0,[.index 1,.field 0,.range 3 2]⟩,true,true⟩] = none := rfl

theorem endEmpty :
    let empty : Loan := ⟨0,⟨0,[.index 1,.field 0,.range 5 5]⟩,true,true⟩
    (snapshot caller blank [empty,shared]).isSome = true ∧
    ((restore (setSlot blank 0 (some (.array []))) [empty] caller).bind (· 0)) = caller 0 :=
  ⟨rfl,rfl⟩

theorem nonTerminal :
    snapshot caller blank [⟨0,⟨0,[.index 1,.field 0,.range 1 2,.index 1]⟩,true,false⟩] = none := rfl

theorem wrongLength :
    restore (setSlot out 0 (some (.array []))) [window] caller = none ∧
    restore (setSlot out 2 (some (.array [byte 7,byte 8]))) [whole] caller = none := ⟨rfl,rfl⟩

theorem missing : Mixed.finish plan args.1 (setSlot out 2 none) .unit = none := rfl

theorem unreadable : Mixed.finish plan args.1 (setSlot out 1 (some .vacant)) .unit = none := rfl

/-- Erased reads do not enforce the type of a scalar. The static
hypothesis really is needed, even if a write-back would run. -/
theorem wrongType :
    (write caller element (.num .u16 7)).isSome = true ∧
    ¬Typed [] (.Int .U8) (.num .u16 7) := by
  refine ⟨rfl,?_⟩
  intro h
  cases h

theorem overflow : ¬Typed [] (.Int .U8) (byte 256) := by
  intro h
  cases h with
  | int fit => exact (by decide : ¬(Mixed.machine .U8).Fits 256) fit

end Makoto.S1.Loans.Nested.Controls
