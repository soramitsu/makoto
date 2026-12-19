import WindowLists

/-! Mixed projections on a common array of non-Copy elements. Slots 2
and 5 both hold the checked index 2. One payload is returned through a
slice, one through an element, and both shared projections overlap. -/
namespace Makoto.S1.Loans.Window.Controls

private def box (n : Int) := Value.box (.num .u8 n)
private def caller : Frame
  | 0 => some (.array [box 1,box 2,box 3,box 4,box 5])
  | 1 => some (.num .usize 0)
  | 2 | 5 => some (.num .usize 2)
  | 3 => some (.num .usize 4)
  | 4 => some (.num .usize 5)
  | _ => none

private def seed : Frame
  | 1 => some (.num .u8 8)
  | _ => none

private def writePart := slice 0 3 ⟨1,2,0,2⟩ true
private def writeOne := atIndex 0 0 3 true
private def seePart := slice 0 2 ⟨2,3,2,4⟩ false
private def seeOne := atIndex 0 4 5 false
private def args := [seeOne,writePart,seePart,writeOne]
private def valAt (i : Nat) := (snapshot caller seed args).bind (fun input => input i)

theorem mixed :
    valAt 0 = some (box 5) ∧ valAt 1 = some (.num .u8 8) ∧
    valAt 2 = some (.array [box 3,box 4]) ∧
    valAt 3 = some (.array [box 1,box 2]) ∧ valAt 4 = some (box 3) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def returned (xs : List Value) : Frame
  | 0 => some (box 8)
  | 2 => some (.array [box 9,box 9])
  | 3 => some (.array xs)
  | _ => none

theorem replacement :
    let out := returned [box 6,box 7]
    let changed := some (Value.array [box 6,box 7,box 3,box 4,box 8])
    (restore out args caller).bind (fun t => t 0) = changed ∧
    (restore out args.reverse caller).bind (fun t => t 0) = changed ∧
    restore (returned [box 6]) args caller = none ∧
    restore (returned [box 6,box 7,box 8]) args caller = none ∧
    restore seed args caller = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem checked :
    snapshot caller seed [seePart,atIndex 0 0 5 true] = none ∧
    snapshot caller seed [seeOne,atIndex 0 0 2 true] = none ∧
    snapshot caller seed [seePart,slice 0 0 ⟨1,3,0,4⟩ true] = none ∧
    snapshot caller seed [slice 0 0 ⟨3,2,4,2⟩ false] = none ∧
    snapshot caller seed [atIndex 0 0 4 true] = none ∧
    snapshot caller seed [slice 0 0 ⟨1,6,0,0⟩ true] = none ∧
    snapshot caller seed [seePart,atIndex 0 2 3 true] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem empty :
    let nil := slice 0 0 ⟨2,2,2,2⟩ true
    snapshot caller seed [nil,slice 0 2 ⟨2,2,2,2⟩ false] = none ∧
    (snapshot caller seed [nil,slice 0 2 ⟨2,5,2,2⟩ false]).isSome = true ∧
    (snapshot caller seed [nil,seeOne,seePart]).isSome = true := by
  exact ⟨rfl,rfl,rfl⟩

end Makoto.S1.Loans.Window.Controls
