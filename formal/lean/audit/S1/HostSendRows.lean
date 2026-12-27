import HostSendProof
import HostDepthScan

/-! Bind the template proofs to a complete symbolic walk and to the
    ordered obligations of the same decoded program. -/
namespace Makoto.S1.HostLive.StaticFlow.SendRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Certificate (p : Schema.Program) (i : Nat) (f : Func) (code : Block)
    (rows : List Obligation) : Prop where
  selected : selection p [i] = true
  fn : p.fns[i]? = some f
  body : f.body = some code
  scan : Ceiling.scan p 96 0 code = true
  absent : Goal.goals p f = none
  walk : HostQuestions.walk p f none = some rows
  ordered : HostQuestions.goals p f = some (rows.mergeSort Obligation.before)
  size : rows.length = 23
  valid : ∀ [m : Meaning], @Wrapper.AllGoals m p rows

variable {p : Schema.Program} {i : Nat} {x : Layout} {f : Func} {code : Block}
  {rows : List Obligation}

def verify (p : Schema.Program) (i : Nat) (x : Layout) : Bool :=
  selection p [i] && p.fns[i]?.any fun f =>
    f.body.any (Ceiling.scan p 96 0) && (Goal.goals p f).isNone &&
    (HostQuestions.walk p f none).any fun rows =>
      rows.length == 23 && rows.all (accepts p x)

theorem verified (ok : verify p i x = true) :
    ∃ f code rows, Certificate p i f code rows := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,
    Option.isNone_iff_eq_none,beq_iff_eq] at ok
  obtain ⟨sel,f,fn,⟨⟨⟨code,body,scan⟩,absent⟩,rows,walk,size,accepted⟩⟩ := ok
  exact ⟨f,code,rows,sel,fn,body,scan,absent,walk,
    by simp [HostQuestions.goals,absent,walk],size,
    fun {_} g mem => valid (List.all_eq_true.mp accepted g mem)⟩

def verifyBytes (bs : List UInt8) (i : Nat) (x : Layout) :=
  (WindowRows.decode bs).any fun p => verify p i x

theorem checked {bs : List UInt8} (ok : verifyBytes bs i x = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f code rows, Certificate p i f code rows := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

theorem Certificate.orderedValid [Meaning] (ok : Certificate p i f code rows) :
    Wrapper.AllGoals p (rows.mergeSort Obligation.before) :=
  fun g mem => ok.valid g ((List.mergeSort_perm _ _).mem_iff.mp mem)

theorem Certificate.initial [Meaning] (ok : Certificate p i f code rows)
    {args : List Full.Value} {s : Store} (good : Static.Admissible p f args)
    (pre : Goal.Requires p f args) (initial : Calls.prepare p f args = some s) :
    Wrapper.Pending p f args code s (fun _ => False) :=
  Wrapper.initialPending ok.walk ok.body ok.valid good pre initial

#print axioms checked
#print axioms Certificate.orderedValid
#print axioms Certificate.initial
end Makoto.S1.HostLive.StaticFlow.SendRows
