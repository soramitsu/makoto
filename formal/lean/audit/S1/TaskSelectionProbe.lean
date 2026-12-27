import TaskChoiceReady

/-! Exercise pool selection and distinguish an inadmissible answer from
    a missing candidate. All actions here use finite synthetic values. -/
namespace Makoto.S1.Tasks.Selection.Control
set_option autoImplicit false

inductive Point
  | start
  | join
  | worker
  | host
  | value (v : Nat)
  | fault
  | make
  | add
  | extract
  | lock

def driver : Machine Point Nat Nat where
  wrap _ x y := (x + y) % 256
  dispatch
    | .start => .spawn 7 .worker fun j => if j.isSome then .join else .value 0
    | .join => .join 2 7 .value
    | .worker => .ret 9
    | .host => .host (· = 8) .value
    | .value v => .ret v
    | .fault => .fault 42
    | .make => .newCell ⟨.atomic,6,254⟩ fun _ => .add
    | .add => .atomic 1 6 (.fetchAddWrap 5 fun _ => .extract)
    | .extract => .intoInner 1 .atomic 6 .value
    | .lock => .withLock 1 6 {
        body := fun v _ out => out = .ok (v+1,0)
        requires := fun _ => True, ensures := fun _ _ _ => True
        resume := .value }

def boot (q : Point) : Pool Point Nat :=
  ⟨Table.empty.push (.live 0 q),Table.empty⟩

def locked (v : Nat) : Pool Point Nat :=
  {(boot .lock) with cells := Table.empty.push ⟨.mutex,6,v⟩}

theorem hostOK : Permitted driver (boot .host) 1 {answer := some 8} := by
  intro t q live
  change some (Thread.live 0 Point.host) = some (.live t q) at live
  cases live
  exact ⟨8,rfl,rfl⟩

theorem wrongHost : ¬ Permitted driver (boot .host) 1 {answer := some 7} := by
  intro h
  obtain ⟨v,answer,pred⟩ := h 0 .host rfl
  cases answer
  contradiction

def lockAnswer : Choice Nat := {lock := some (fun _ => true,6,0)}

theorem lockOK : Permitted driver (locked 5) 1 lockAnswer := by
  intro t q live
  change some (Thread.live 0 Point.lock) = some (.live t q) at live
  cases live
  exact ⟨5,fun _ => true,6,0,rfl,rfl,rfl⟩

theorem staleLock : ¬ Permitted driver (locked 8) 1 lockAnswer := by
  intro h
  obtain ⟨old,oracle,write,y,read,answer,body⟩ := h 0 .lock rfl
  change some (Cell.mk .mutex 6 8) = some ⟨.mutex,6,old⟩ at read
  cases read
  change some ((fun _ : Nat => true),6,0) = some (oracle,write,y) at answer
  cases answer
  change Except.ok (6,0) = (Except.ok (9,0) : Except Nat (Nat × Nat)) at body
  cases body

def checks : Bool := Id.run do
  let pool := boot .start
  let some deny := select driver pool 1 {} | return false
  let some (.live 0 (.value 0)) := deny.tasks.read 1 | return false
  unless deny.tasks.next == 2 && (deny.tasks.read 2).isNone do return false
  let grant : Input Nat := (1,{grant := true})
  let some child := replay driver pool [grant] | return false
  if (select driver child 1 {}).isSome || (select driver child 3 {}).isSome then return false
  let some done := select driver child 2 {} | return false
  let some (.done 7 9) := done.tasks.read 2 | return false
  if (select driver done 2 {}).isSome then return false
  let some joined := replay driver pool [grant,(2,{}),(1,{})] | return false
  let some (.live 0 (.value 9)) := joined.tasks.read 1 | return false
  if (joined.tasks.read 2).isSome || (select driver joined 1 {}).isSome then return false
  let bad := {done with tasks := done.tasks.put 2 (some (.done 6 9))}
  if (select driver bad 1 {}).isSome then return false
  let some endCell := replay driver (boot .make) [(1,{}),(1,{}),(1,{})] | return false
  let some (.live 0 (.value 3)) := endCell.tasks.read 1 | return false
  if (endCell.cells.read 1).isSome then return false
  let some made := select driver (boot .make) 1 {} | return false
  let wrong := {made with cells := made.cells.put 1 (some ⟨.mutex,6,254⟩)}
  let badTag := {made with cells := made.cells.put 1 (some ⟨.atomic,7,254⟩)}
  if (select driver wrong 1 {}).isSome || (select driver badTag 1 {}).isSome then return false
  if (select driver (boot .fault) 1 {}).isSome || (select driver (boot .host) 1 {}).isSome ||
      (select driver (locked 5) 1 {}).isSome then return false
  let some lockedOut := select driver (locked 5) 1 lockAnswer | return false
  let some ⟨.mutex,6,6⟩ := lockedOut.cells.read 1 | return false
  let some hostOut := select driver (boot .host) 1 {answer := some 8} | return false
  let some (.live 0 (.value 8)) := hostOut.tasks.read 1 | return false
  return true

end Makoto.S1.Tasks.Selection.Control

def main : IO Unit := do
  unless Makoto.S1.Tasks.Selection.Control.checks do
    throw (IO.userError "selected task control failed")
  IO.println ("Scheduler choices, both forks, join and erase, atomic wrap and extraction, " ++
    "host and lock answers, invalid handles and terminal actions checked")
