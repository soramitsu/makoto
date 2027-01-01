import WindowsWorkerCheck

/-! Interleave two joins and a detach at the Windows task lock.
    Only each worker's own order is fixed. These are registry histories,
    independent of whether one caller can issue all three operations. -/
open Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false

private abbrev History := List (Change Nat)
private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def shuffle : History → History → List History
  | [],ys => [ys]
  | xs,[] => [xs]
  | x::xs,y::ys =>
    ((shuffle xs (y::ys)).map (x :: ·)) ++ ((shuffle (x::xs) ys).map (y :: ·))
termination_by xs ys => xs.length + ys.length

private def joinOrders (i v : Nat) : List History :=
  let reserve := Change.update (V := Nat) i (.reserve 1) .keep
  let done := Change.update i (.finish v) .keep
  let copy := Change.update i (.collect 1) (.copy 1 v)
  [[reserve,done,copy],[done,reserve,copy]]

private def detachOrders (i v : Nat) : List History :=
  [[.update i (.detach 1) .keep,.update i (.finish v) (.drop v)],
   [.update i (.finish v) .keep,.update i (.detach 1) (.drop v)]]

private def starts : History := [.spawn 1,.skip,.fail,.spawn 1,.spawn 1]

private def interleavings : IO Nat := do
  let mut count := 0
  for a in joinOrders 2 17 do
    for b in joinOrders 4 23 do
      for ab in shuffle a b do
        for c in detachOrders 5 31 do
          for xs in shuffle ab c do
            let some ⟨5,[]⟩ := Links.check Links.start (starts ++ xs)
              | fail "expected counter 5 and no remaining workers"
            count := count + 1
  -- Two local orders per worker, then choose 3 of 6 and 2 of 8 positions.
  unless count == 8 * 20 * 28 do fail "incomplete interleavings"
  return count

private def controls : IO Nat := do
  let booked : History := starts ++ [.update 2 (.reserve 1) .keep]
  let ready := booked ++ [.update 2 (.finish 17) .keep]
  let copy := Change.update (V := Nat) 2 (.collect 1) (.copy 1 17)
  let own := starts ++ [.update 2 (.transfer 1 2) .keep]
  unless (Links.check Links.start own).isSome do fail "transfer before self-join"
  let cases : List (String × History) := [
    ("wrong caller",ready ++ [.update 2 (.collect 4) (.copy 4 17)]),
    ("wrong recipient",ready ++ [.update 2 (.collect 1) (.copy 4 17)]),
    ("wrong value",ready ++ [.update 2 (.collect 1) (.copy 1 23)]),
    ("second copy",ready ++ [copy,copy]),
    ("rolled back ID",starts ++ [.update 3 (.finish 17) .keep]),
    ("premature copy",booked ++ [copy]),
    ("self-join",own ++ [.update 2 (.reserve 2) .keep]),
    ("before spawn",[.update 2 (.finish 17) .keep,.spawn 1]),
    ("wrong disposal",starts ++ [.update 5 (.detach 1) .keep,.update 5 (.finish 31) (.drop 23)])]
  for (name,xs) in cases do
    if (Links.check Links.start xs).isSome then fail name
  let last := 2^64 - 1
  let some full := Links.check (V := Nat) ⟨last-1,[]⟩ [.skip,.fail] | fail "last ID"
  unless full.last == last && full.rows.isEmpty do fail "rollback at limit"
  for op in [Change.skip,.spawn 1] do
    if (Links.check full [op]).isSome then fail "ID overflow"
  return cases.length + 2

def main (_ : List String) : IO Unit := do
  let count ← interleavings
  let rejected ← controls
  IO.println s!"{count} registry shuffles ended at ID 5 with no workers."
  IO.println s!"{rejected} malformed histories and counter overflows rejected."
