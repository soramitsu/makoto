import LoanTraceExact
import LoanCounterFinal

/-! The combined release, the typed Core proof and the actual nested
trace agree on the same decoded program and resulting counter frame. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

open Sequence.Certificates
open Sequence.Certificates.Link.Combined (Certified dataCore)
open Windows

def direct (e : Inner.Event) := (e.held 0).isNone

theorem single {r : Record} {s : Frame} (h : Restored s r) :
    r.events.length = 5 ∧ (r.events.filter direct).length = 2 := by
  have pattern : r.events.map Inner.view = Inner.pattern := by
    cases h with
    | direct _ checked _ _ _ _ | step _ _ _ _ checked _ _ _ _ => exact checked.sites
  have len := congrArg List.length pattern
  rw [List.length_map] at len
  let vacant := fun v : Inner.View => v.2.2.2.2.2.1
  have seen := congrArg (fun l => (l.filter vacant).length) pattern
  dsimp only at seen
  rw [List.filter_map,List.length_map] at seen
  exact ⟨len,seen⟩

theorem number {log : List Record} (h : Safe log) :
    (log.flatMap Record.events).length = 5 * log.length ∧
    ((log.flatMap Record.events).filter direct).length = 2 * log.length := by
  induction log with
  | nil => exact ⟨rfl,rfl⟩
  | cons r log ih =>
    obtain ⟨s,ok⟩ := h r (by simp)
    obtain ⟨all,held⟩ := single ok
    obtain ⟨old,empty⟩ := ih (fun t mem => h t (by simp [mem]))
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons,
      all,held,old,empty]
    constructor <;> omega

def Checked (p : Schema.Program) :=
  ∀ n : Nat, n ≤ 255 → ∀ x y u v o,
    ∃ t : State, ∃ i, Execution p 9 7 (argument n (rows x y u v)) o (some (.num .u16 n)) t i ∧
      Structured.contract n (written x y u v) (some (.num .u16 n)) t.frame ∧
      t.frame = (Loop.answer n x y u v).frame ∧
      t.history.map tag = none :: stamps n n ∧ t.history.length = n+1 ∧
      (t.history.flatMap Record.events).length = 5 * (n+1) ∧
      ((t.history.flatMap Record.events).filter direct).length = 2 * (n+1)

theorem count : Checked merged := by
  intro n fit x y u v o
  obtain ⟨result,t,i,post,run⟩ := safe (s := argument n (rows x y u v)) Structured.original
    (Structured.derive fit x y u v) rfl o
  obtain ⟨rfl,frame,tags⟩ := execution fit run
  have len := congrArg List.length tags
  rw [List.length_map,List.length_cons,stamp_length] at len
  obtain ⟨all,empty⟩ := number run.safe
  rw [len] at all empty
  exact ⟨t,i,run,post,frame,tags,len,all,empty⟩

theorem certified : Certified ∧ ∀ p,
    CoreBytes.Projected (Identity.pack dataCore) Schema.decode p → Checked p := by
  refine ⟨Sequence.Certificates.Link.Combined.verified,?_⟩
  intro p read
  cases Sequence.Certificates.Link.Combined.same_program.unique read
  exact count

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced
