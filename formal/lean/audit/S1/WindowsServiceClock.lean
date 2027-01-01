import WindowsServicePrefix
import HostCellEntryStart

/-! The history counts interpreter steps. The program clock charges
    instructions. A return at its final tick is permitted. A constructor
    still needs the step at the scheduled instruction. -/
namespace Makoto.S1.WindowsSource.EchoLaunch
open Schema Raw.Full HostLive HostLive.StaticFlow.CellStep.Constructor
open HostLive.StaticFlow.CellStep Entry
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c z : Raw.Config Raw.Window} {s v : HostBox.Memory obs} {bs : List UInt8} {t : Store}
    {why : Raw.Full.Fault} {out : Dispatch.Result obs}

theorem history {S V E : Type} {eng : Engine S V E} {start : S} {answer : Answer Raw.Window S V}
    (ok : drive Raw.machine eng p f b n c start = .success answer) :
    0 < answer.choices.length ∧ answer.choices.length ≤ n ∧
    ∀ m, if answer.choices.length ≤ m then drive Raw.machine eng p f b m c start = .success answer
      else ∃ j ticks, drive Raw.machine eng p f b m c start = .rejected eng.limit j ticks := by
  induction n generalizing c start answer with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i time
    split at ok <;> try contradiction
    rename_i d effect
    split at ok <;> try contradiction
    rename_i shape
    split at ok <;> try contradiction
    · rename_i status result
      cases rest : drive Raw.machine eng p f b n (Raw.step Raw.machine p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success last =>
        rw [rest] at ok
        cases ok
        obtain ⟨_,bound,again⟩ := ih rest
        refine ⟨Nat.succ_pos _,Nat.succ_le_succ bound,?_⟩
        intro m
        cases m with
        | zero => exact ⟨_,_,rfl⟩
        | succ m =>
          simp only [drive,time,Bool.false_eq_true,ite_false,effect,shape,ite_true,status,result,
            List.length_cons,Nat.succ_le_succ_iff]
          specialize again m
          split at again
          · rename_i room
            rw [if_pos room,again]
            rfl
          · rename_i low
            obtain ⟨j,ticks,h⟩ := again
            rw [if_neg low,h]
            exact ⟨j,ticks,rfl⟩
    · rename_i v status result
      split at ok <;> try contradiction
      rename_i done
      cases ok
      refine ⟨Nat.zero_lt_succ _,Nat.succ_le_succ (Nat.zero_le _),?_⟩
      intro m
      cases m with
      | zero => exact ⟨_,_,rfl⟩
      | succ m =>
        simp only [drive,time,Bool.false_eq_true,ite_false,effect,shape,ite_true,status,result,done,
          List.length_cons,List.length_nil,Nat.succ_le_succ_iff,Nat.zero_le]

def LimitedRead (bs : List UInt8) (a : HostBox.Request obs) :=
  ∃ i ticks, Dispatch.read bs a = .ordinary (.rejected .limit i ticks)

theorem readLimit (dec : Raw.decodeAll bs = some p) (short : Limited p a) :
    LimitedRead bs a := by
  obtain ⟨_,i,ticks,err⟩ := short
  exact ⟨i,ticks,by
    simp only [Dispatch.read,EchoLock.decodeExact,dec]
    exact Dispatch.givenUp err (by decide)⟩

theorem handoff (dec : Raw.decodeAll bs = some p) (arrive : Opening p a q f c t) :
    ∃ k, k < a.fuel ∧ q.ctrl.ticks < a.budget.steps ∧
      Live Raw.machine (Entry.engine obs a.oracle) p f a.budget k c (HostBox.start a f t) q.ctrl q.data ∧
      ∀ fuel steps, let u := refuel (recap a steps) fuel
        if k < fuel ∧ q.ctrl.ticks < steps then
          ∃ w, Dispatch.read bs u = .handoff w ∧ w.ctrl = q.ctrl
        else LimitedRead bs u := by
  obtain ⟨last,k,room,path⟩ := arrive.arrived
  refine ⟨k,room,last.time,path,?_⟩
  intro fuel steps
  have exactCost := thresholds arrive room path fuel steps
  dsimp only at exactCost ⊢
  split at exactCost
  · rename_i paid
    obtain ⟨w,hit,same⟩ := exactCost
    rw [if_pos paid]
    refine ⟨w,?_,same⟩
    simp only [Dispatch.read,EchoLock.decodeExact,dec]
    exact Dispatch.handoff.mpr (open_iff.mp hit)
  · rename_i low
    rw [if_neg low]
    exact readLimit dec exactCost

#print axioms history
#print axioms readLimit
#print axioms handoff
end Makoto.S1.WindowsSource.EchoLaunch
