import LoanInnerMachine
import LoanVacancyChecked

/-! The exact arguments, held roots, replies and resumed roots of the
five nested calls. A second fan invocation sees both the first reply
and the later relay edits, including the byte read from a shared row. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Inner
open Fixture (Row byte)
open Example (outerInput payload)
open Sequence.Demo (atIndex)
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 18000000

structure Slots where
  held : Option Value
  params : List (Option Value)
  returned : List (Option Value)
  resumed : Option Value

def slots (e : Event) : Slots :=
  ⟨e.held 0,e.plan.loans.map fun l => e.entry l.formal,
    e.plan.loans.map fun l => e.reply l.formal,e.resumed 0⟩

def fan (u v : Row) : Slots :=
  ⟨none,[some (payload u v)],[some (Fixture.output true u v)],some (Fixture.output true u v)⟩

def writer (u v : Row) : Slots :=
  let shared := Value.array [byte v.a,byte v.b]
  ⟨some (payload u v),
   [some (.array [byte u.a,byte u.b]),some (byte u.c),some (byte v.flag),some shared],
   [some (.array [byte v.a,byte u.b]),some (byte 8),some (byte 9),some shared],
   some (Fixture.output true u v)⟩

def expectedSlots (x y u v : Row) : List Slots :=
  let nextU := {u with a := v.a,c := 8,flag := 9}
  let nextV := {v with a := y.flag,flag := 9}
  [⟨some (Combined.rows x y u v),
    [some (payload u v),some (payload x y)],
    [some (Sequence.Demo.updated y u v),some (payload x y)],
    some (Combined.written x y u v)⟩,
   fan u v,writer u v,fan nextU nextV,writer nextU nextV]

theorem contents (x y u v : Row) :
    (simulate (atIndex 1) Sequence.plain 4 8 (outerInput x y u v)).map
      (fun t => t.2.map slots) = some (expectedSlots x y u v) := by rfl

end Makoto.S1.Loans.Nested.Borrow.Joint.Inner
