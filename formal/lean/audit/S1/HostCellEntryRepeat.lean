import HostCellEntryScan

/-! Replay a recorded prefix against any tape with the recorded answers.
    No conclusion about a short run is inferred from failure to find a
    constructor. Prove the ordinary evaluator returned a limit as well. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {stock : List Nat}
    {stack : Raw.Spine Raw.Window} {d : HostBox.Change obs}

variable {r : Report obs}

theorem length (ok : scan p f b o n c s = some r) : 0 < r.length ∧ r.length ≤ n := by
  induction n generalizing c s r with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
    obtain ⟨_,_,rest⟩ := ok
    split at rest <;> try contradiction
    · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at rest
      obtain ⟨_,_,_,_,rfl⟩ := rest
      simp
    · simp only [Option.bind_eq_some_iff,Calls.guarded] at rest
      obtain ⟨_,_,res⟩ := rest
      split at res <;> try contradiction
      · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at res
        obtain ⟨_,_,rfl⟩ := res
        simp
      · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at res
        obtain ⟨next,h,rfl⟩ := res
        exact ⟨Nat.zero_lt_succ _,Nat.succ_le_succ (ih h).2⟩

theorem repeatRun (ok : scan p f b o n c s = some r) (same : agrees rs r.log)
    (u : Heap.Oracle) (k i : Nat) (stock : List Nat) :
    Verdict r rs i stock k (seek p f b u k c (replace s rs i stock))
      (drive Raw.machine (engine obs u) p f b k c (replace s rs i stock)) := by
  induction n generalizing c s r rs k with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero =>
      rw [Verdict,if_pos (length ok).1]
      exact ⟨rfl,_,_,rfl⟩
    | succ k =>
      rw [scan] at ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
        Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨_,⟨plain,time⟩,rest⟩ := ok
      have room : spent Raw.machine b c = false := by unfold spent; split <;> simp [time]
      simp only [seek,time,decide_true,guard,ite_true,Option.bind_eq_bind,Option.pure_def,
        Option.bind_some,drive,room,Bool.false_eq_true,ite_false]
      split at rest <;> try contradiction
      · rename_i fail
        simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
          List.isEmpty_iff] at rest
        obtain ⟨req,made,_,empty,rfl⟩ := rest
        have head : agrees rs (record s (ask p s c.live.stack)) := by rw [empty]; exact trivial
        have run := effect (s := s) (f := f) plain head i stock o u
        rw [fail] at run
        have again : make p b (⟨c,replace s rs i stock,fun _ => none⟩ : Node obs) = some req := made
        simp [run,output,Verdict,Matches,boundary,again,unused]
      · rename_i d ran
        simp only [Option.bind_eq_some_iff,Calls.guarded] at rest
        obtain ⟨_,shape,res⟩ := rest
        have typed (tape : Machine.Tape obs) :
            (engine obs u).shape p f (replace d.data tape i stock) = true := shape
        split at res <;> try contradiction
        · rename_i v returned result
          simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at res
          obtain ⟨_,finished,rfl⟩ := res
          have run := effect (s := s) (f := f) plain same i stock o u
          rw [ran] at run
          have done (tape : Machine.Tape obs) :
              (engine obs u).finish p f (replace d.data tape i stock) v = true := finished
          simp [run,output,typed,returned,result,done,Verdict,Matches,view]
        · rename_i running result
          simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at res
          obtain ⟨next,h,rfl⟩ := res
          obtain ⟨head,tail,eq⟩ := pieces (xs := record s (ask p s c.live.stack))
            (ys := next.log) same
          have run := effect (s := s) (f := f) plain head i stock o u
          rw [ran] at run
          simp only [run,output,typed,running,result,decide_true,Option.isNone_none,
            Bool.and_self,ite_true,Option.bind_some]
          exact previous eq (ih h tail k) _

#print axioms length
#print axioms repeatRun

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
