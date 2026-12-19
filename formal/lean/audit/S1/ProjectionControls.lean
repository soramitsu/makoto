import ProjectionExec

namespace Makoto.S1.Projection.Controls
open Loans

private def bytes (xs : List Nat) (i : Nat) : Option Value :=
  if i = 0 then some (.array (xs.map byte)) else none

private def input := bytes [1,2,3,4,5]

private def rev : Ranges := ⟨0,0,8,12,5,3,5,1,2,5⟩

private def check (r : Ranges) := (r.fill input).toOption.bind fun f => f 0

theorem reverse_windows :
    check rev = some (.array [byte 1,byte 12,byte 3,byte 8,byte 5]) ∧
    check {rev with i := 2} = none ∧
    check {rev with j := 1} = none ∧
    check {rev with lo₁ := 1} = none ∧
    check {rev with hi₁ := 6} = none ∧
    check {rev with lo₁ := 5} = none ∧
    check {rev with hi₂ := 4} = none ∧
    check {rev with hi₂ := 0} = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def pair : Frame := fun i =>
  if i = 0 then some (.record 0 [.unit,.box (.record 2 [byte 7,byte 8]),.unit]) else none
private def fst : Loan := field 0 0 0 [.field 1,.deref]
private def snd : Loan := field 0 1 1 [.field 1,.deref]
private def root : Loan := Loans.projected 0 1 [.field 1]
private def bad : Loan := field 0 1 2 [.field 1,.deref]

theorem nested :
    (snapshot pair (fun _ => none) [fst,snd]).isSome = true ∧
    snapshot pair (fun _ => none) [fst,root] = none ∧
    snapshot pair (fun _ => none) [fst,bad] = none ∧
    snapshot pair (fun _ => none) [fst,{fst with formal := 1}] = none ∧
    (restore (fun i => some (byte i)) [fst,snd] pair).bind (fun f => f 0) =
      some (.record 0 [.unit,.box (.record 2 [byte 0,byte 1]),.unit]) ∧
    (restore (fun i => some (byte i)) [snd,fst] pair).bind (fun f => f 0) =
      some (.record 0 [.unit,.box (.record 2 [byte 0,byte 1]),.unit]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


end Makoto.S1.Projection.Controls
