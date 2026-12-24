import TrajectoryProgram

/-! Evaluate the repeated vector and scalar blocks against one contiguous
slice of each input column. The smaller windows keep bit shifts bounded.
The proof in TrajectoryMemory relates every successful read to bytes of
a single immutable image, including reads crossing a row boundary. -/
namespace NiuePay.Trajectory
open RetailDecode
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

structure Window where
  first : Nat
  rows : Nat
  kind : Nat
  due : Nat
  received : Nat
  waived : Nat
  count : Nat
  assessedCount : Nat
  assessedFee : Nat
  flags : Nat

def readAt (lo size data a n : Nat) : Nat × Bool :=
  (cut (data >>> (8*(a-lo))) (8*n), decide (lo ≤ a ∧ a+n ≤ lo+size))

def reader (w : Window) : Reader := fun stack a n =>
  if base ≤ a then readAt base 4096 stack a n
  else if a < 0x20285ee00 then readAt (0x201f0bdc0+w.first) w.rows w.kind a n
  else if a < 0x20385ee00 then readAt (0x20285ee00+8*w.first) (8*w.rows) w.due a n
  else if a < 0x20485ee00 then readAt (0x20385ee00+8*w.first) (8*w.rows) w.received a n
  else if a < 0x20585ee00 then readAt (0x20485ee00+8*w.first) (8*w.rows) w.waived a n
  else if a < 0x20685ee00 then readAt (0x20585ee00+8*w.first) (8*w.rows) w.count a n
  else if a < 0x20785ee00 then readAt (0x20685ee00+8*w.first) (8*w.rows) w.assessedCount a n
  else if a < 0x208f0bdc0 then readAt (0x20785ee00+8*w.first) (8*w.rows) w.assessedFee a n
  else readAt (0x208f0bdc0+w.first) w.rows w.flags a n

def rounds (f : Frame → Frame) : Nat → Frame → Frame :=
  Nat.rec id (fun _ g s => g (f s))

def batch (w : Window) (s : Frame) : Frame :=
  let read := reader w
  leave read (rounds (body read) 32 (enter read s))

def picks (r : Reader) : Nat → Nat → Frame → Frame
  | 0, _, s => s
  | n+1, bits, s =>
    let f := if bits.testBit 0 then payment else maintenance
    picks r n (bits >>> 1) (f r s)

def suffix (w : Window) (bits : Nat) (s : Frame) : Frame :=
  let read := reader w
  finish read (picks read w.rows bits (prepare read s))

def matchFrame (s t : Frame) : Bool :=
  s.ok && (s.pc == t.pc) && (s.stack == t.stack) && decide (s.regs = t.regs) && t.ok

theorem matchFrame_eq {s t : Frame} (ok : matchFrame s t = true) : s = t ∧ t.ok = true := by
  cases s
  cases t
  simp only [matchFrame,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨e,rfl⟩,rfl⟩,rfl⟩,u⟩ := ok
  simp [e,u]

structure Computed (f : Frame → Frame) (s t : Frame) : Prop where
  equal : f s = t
  good : t.ok = true

theorem compute {f : Frame → Frame} {s t : Frame} (ok : matchFrame (f s) t = true) :
    Computed f s t := ⟨(matchFrame_eq ok).1,(matchFrame_eq ok).2⟩

#print axioms matchFrame_eq
#print axioms compute
end NiuePay.Trajectory
