import HostLoopContracts
import HostSendRows

/-! Use all 23 obligations of the sender, including both exits, and
    require the checked loop shape on that same decoded body. -/
namespace Makoto.S1.HostLive.StaticFlow.SendRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

def acceptsLoop (p : Schema.Program) (i : Nat) (x : Layout) :=
  verify p i x && p.fns[i]?.any fun f =>
    !f.mayDiverge && f.body.any (Repeat.supported p f)

def loopBytes (bs : List UInt8) (i : Nat) (x : Layout) :=
  (WindowRows.decode bs).any fun p => acceptsLoop p i x

theorem certified {bs : List UInt8} {i : Nat} {x : Layout} (ok : loopBytes bs i x = true) :
    ∃ p f code rows, (∀ q, Represents bs q ↔ q = p) ∧ Certificate p i f code rows ∧
      (∀ [m : Meaning], @Wrapper.AllGoals m p (rows.mergeSort Obligation.before)) ∧
      ∀ base obs, @Repeat.Correct (HostQuestions.Fixed.extend p obs base)
        p i (Repeat.duration code + 1) obs := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨rowsOK,test⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨f,code,rows,proof⟩ := verified rowsOK
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  simp only [proof.fn,proof.body,Option.any_some,Bool.and_eq_true,Bool.not_eq_true'] at test
  have exactRows : Repeat.questions p i = some (code,rows.mergeSort Obligation.before) := by
    simp [Repeat.questions,proof.selected,proof.fn,proof.body,proof.walk,proof.absent,proof.scan,
      test.1,test.2,_root_.guard]
  refine ⟨p,f,code,rows,uniqueAt decoded,proof,fun {_} => proof.orderedValid,?_⟩
  intro base obs
  letI := HostQuestions.Fixed.extend p obs base
  exact (Repeat.allGoalsCorrect decoded exactRows
    (HostQuestions.Fixed.extendAgrees p obs base) proof.orderedValid).2.2

#print axioms certified
end Makoto.S1.HostLive.StaticFlow.SendRows
