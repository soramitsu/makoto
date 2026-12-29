import EchoDrain

/-! For every trace, at most the original number of bytes is reported.
    If processing can continue, the buffer contains exactly the suffix
    following those bytes, with room for another receive. -/
namespace Makoto.S1.Raw.Full.Goal.EchoBuffer
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {W : Type} {send : Send W} {p : Program} {stream : Calls.Oracle}
  {w : W} {xs : List Int} {u : Nat} {out : Result W}

structure Safe (xs : List Int) (u : Nat) (out : Result W) : Prop where
  ready : Ready out.buffer out.used
  bounded : out.sent.length ≤ u
  front : out.sent = (view xs u).take out.sent.length
  attempts : out.attempts ≤ u
  resume : out.stop = false → out.used < 4096 ∧ 10 ∉ view out.buffer out.used ∧
    out.sent ++ view out.buffer out.used = view xs u

theorem Drain.safe (trace : Drain p stream send w xs u out) (start : Ready xs u) : Safe xs u out := by
  induction trace with
  | empty =>
    exact ⟨start,Nat.le_refl _,by simp,Nat.le_refl _,by simp [view]⟩
  | wait pos call =>
    obtain ⟨_,_,_,_,⟨_,eq,_⟩,_⟩ := call
    refine ⟨start,Nat.zero_le _,by simp,pos,?_⟩
    intro _
    rcases start.cases with ⟨_,space,none⟩|⟨big,_⟩|⟨got,_⟩
    · exact ⟨space,none,rfl⟩
    · unfold overflow at big; omega
    · omega
  | full pos _ =>
    exact ⟨start,Nat.zero_le _,by simp,pos,by intro h; contradiction⟩
  | @short _ xs u k _ s _ le _ _ short =>
    have size : ((view xs u).take s).length = s := by
      rw [List.length_take,start.length,Nat.min_eq_left (by omega)]
    exact ⟨start,by change ((view xs u).take s).length ≤ u; omega,
      by dsimp; rw [size],by dsimp; omega,by intro h; contradiction⟩
  | @next _ xs u k _ ys out pos le _ _ change _ ih =>
    obtain ⟨_,_,_,_,⟨_,_,next,same⟩,_⟩ := change
    obtain ⟨ready,bound,front,count,resume⟩ := ih next
    have size : ((view xs u).take k).length = k := by
      rw [List.length_take,start.length,Nat.min_eq_left le]
    refine ⟨ready,?_,?_,?_,?_⟩
    · dsimp
      rw [List.length_append,size]
      omega
    · dsimp
      rw [List.length_append,size,List.take_add,← same,← front]
    · dsimp; omega
    · intro ongoing
      obtain ⟨space,none,buffer⟩ := resume ongoing
      refine ⟨space,none,?_⟩
      dsimp
      rw [List.append_assoc,buffer,same,List.take_append_drop]

theorem Safe.conserved (safe : Safe xs u out) (ready : Ready xs u)
    (again : out.stop = false) : out.sent.length + out.used = u := by
  have h := congrArg List.length (safe.resume again).2.2
  rwa [List.length_append,safe.ready.length,ready.length] at h

theorem Safe.room (safe : Safe xs u out) (ready : Ready xs u) (again : out.stop = false) :
    0 < 4096 - out.used ∧ out.sent.length + out.used ≤ 4096 := by
  rw [safe.conserved ready again]
  exact ⟨Nat.sub_pos_of_lt (safe.resume again).1,ready.fits⟩

#print axioms Drain.safe
#print axioms Safe.conserved
#print axioms Safe.room
end Makoto.S1.Raw.Full.Goal.EchoBuffer
