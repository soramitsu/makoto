import LoanVacancyChecked

/-! Compare the executable stacks after every transition. -/
open Makoto.S1 Loans.Nested Loans.Nested.Borrow Loans.Nested.Borrow.Joint
open CoreVC.Native.Example.CheckedMixed

private def x : Fixture.Row := ⟨11,12,13,14,15,16,17⟩
private def y : Fixture.Row := ⟨21,22,23,24,25,26,27⟩
private def u : Fixture.Row := ⟨31,32,33,34,35,36,37⟩
private def v : Fixture.Row := ⟨41,42,43,44,45,46,47⟩
private def expected := Combined.rows x y ⟨27,32,8,34,35,36,9⟩ ⟨27,8,43,44,45,46,9⟩
private def reverseOrder : Choice := ⟨fun _ _ ls => ls.reverse,List.reverse⟩

private def trial (order : Schedule) : IO Unit := do
  let mut original := initial Dispatch.caller (Dispatch.input x y u v)
  let mut physical := original
  let mut suspended := 0
  let mut pushes := 0
  let mut pops := 0
  let mut peak := 0
  let mut steps := 0
  for i in [:5000] do
    if physical.scalar.stack.isEmpty then break
    let d := Sequence.Demo.atIndex 1
    let some (_,model) := step prog d Dispatch.route (order i) original |
      throw (IO.userError "model failure")
    let some (label,c) := Vacancy.next prog d Dispatch.route (order i) physical |
      throw (IO.userError "physical stack failure")
    let old := model.memory.saved
    let new := c.memory.saved
    unless old.length == new.length && old.all (fun a => (a.base 0).isSome)
      && new.all (fun a => (a.base 0).isNone)
      && (old.zip new).all (fun (a,b) => a.id == b.id && a.key == b.key) do
      throw (IO.userError "incorrect caller slots")
    let some observed := c.memory.current.frame 0 | throw (IO.userError "vacant callee")
    let some reference := model.memory.current.frame 0 | throw (IO.userError "vacant original")
    unless observed.same reference do throw (IO.userError "changed active array")
    match label with
    | .silent => pure ()
    | .push _ _ => pushes := pushes + 1
    | .pop _ =>
      unless observed.same expected do throw (IO.userError "wrong writeback")
      pops := pops + 1
    steps := steps + 1
    suspended := suspended + new.length
    peak := max peak new.length
    physical := c
    original := model
  let t := physical.scalar.frame
  unless physical.scalar.stack.isEmpty && original.scalar.stack.isEmpty && physical.memory.saved.isEmpty
      && [t 0,t 1,t 2,t 3] == [some 9,some 9,some 255,some 255]
      && steps == 4785 && pushes == 266 && pops == pushes && peak == 2 do
    throw (IO.userError "incomplete execution")
  IO.println s!"{steps} transitions, {pops} returns, {suspended} vacant slots observed, peak {peak}."

def main : IO Unit := do
  trial (fun _ => plain)
  trial (fun _ => reverseOrder)
  trial (fun i => if i % 2 = 0 then plain else reverseOrder)
