import LoanSummarySound
import LoanLengthsOuter

/-! The contracts describe values, independently of the sequence
commands, the call graph and the child interpreter. The child may use
any temporary slots. Only installed formal values affect restoration. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary
open Sequence Sequence.Demo Example Fixture Lengths Lengths.Use
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 65536

def putValue : Value → Value → Option Value
  | .array (_::xs), .array (d::_) => some (.array (d::xs))
  | _,_ => none

def fanValue : Value → Option Value
  | .record 1 [.record 0 [.array (_::b::_::xs),flag], .record 0 [.array (a::ys),_]] =>
    some (.record 1 [.record 0 [.array (a::b::byte 8::xs),flag],
      .record 0 [.array (a::ys),byte 9]])
  | _ => none

def relayValue (k : Nat) : Value → Value → Option Value
  | .record 1 [.record 0 [.array (_::b::_::xs),_], .record 0 [.array (_::ys),_]],
    .record 1 [_,.record 0 [_,flag]] =>
    some (.record 1 [.record 0 [.array (flag::b::byte 8::xs),byte 9],
      .record 0 [.array ((flag::ys).set k (byte 8)),byte 9]])
  | _,_ => none

def dispatchValue (k : Nat) : Value → Option Value
  | .array [other,root] => return .array [other,← relayValue k root other]
  | _ => none

def effects (k : Nat) : Spec
  | 5,_,s,t =>
    t 0 = (do putValue (← s 0) (← s 3)) ∧ t 1 = some (byte 8) ∧
    t 2 = some (byte 9) ∧ t 3 = s 3
  | 6,_,s,t => t 0 = (s 0).bind fanValue
  | 7,_,s,t => t 0 = (do relayValue k (← s 0) (← s 1)) ∧ t 1 = s 1
  | 8,_,s,t => t 0 = (s 0).bind (dispatchValue k)
  | _,_,s,t => t = s

def answer (k : Nat) (y u v : Row) : Value :=
  .record 1 [{u with a := y.flag, c := 8, flag := 9}.value,
    .record 0 [.array ([byte y.flag,byte v.b,byte v.c,byte v.d,byte v.e,byte v.f].set k (byte 8)),
      byte 9]]

theorem originalAnswer (y u v : Row) : answer 1 y u v = updated y u v := rfl

variable {plan : Mixed.Plan} {s t out a b : Frame} {ls : List Loan} {k : Nat}

/-- The normal return protocol consumes only the exclusive formals.
An alternative frame agreeing on those slots restores the same caller,
including after several disjoint updates of one root. -/
theorem sameRestore (agree : ∀ l ∈ ls, l.exclusive = true → a l.formal = b l.formal) :
    ∀ base, restore a ls base = restore b ls base := by
  induction ls with
  | nil => exact fun _ => rfl
  | cons l rest ih =>
    intro base
    have tail := ih (fun x h => agree x (List.mem_cons_of_mem _ h))
    cases h : l.exclusive with
    | false => simpa only [restore,h,Bool.false_eq_true,if_false] using tail base
    | true => simp only [restore,h,if_true,agree l List.mem_cons_self h,tail]

theorem installed (back : Return plan s out t)
    (agree : ∀ l ∈ plan.loans, l.exclusive = true → a l.formal = out l.formal) :
    restore a plan.loans (Mixed.caller s plan) = some t := by
  rw [sameRestore agree]
  exact back.completed.actions.restores

theorem single {s out t : Frame} {v : Value} (back : Return fanPlan s out t)
    (root : out 0 = some v) : t = setSlot s 0 (some v) := by
  have eq := installed (a := fun _ => some v) back
    (fun l mem _ => by cases List.mem_singleton.mp mem; exact root.symm)
  exact Option.some.inj eq.symm

end Makoto.S1.Loans.Nested.Borrow.Summary
