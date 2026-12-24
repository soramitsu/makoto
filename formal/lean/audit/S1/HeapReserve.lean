import HeapBridge
import audit.NativeProof.WideReserve

/-! The machine-word plan and the S1 transition consume the same
allocator answer and return the same capacity on every branch. This
identifies the concrete reply, which is stronger than proving only
the lower bound in the contract. -/
namespace Makoto.S1.Heap.Reservation
open NativeProof
open NativeProof.ByteReserve (Word)
open Contracts Schema

variable {α : Type} {xs : List α} {len cap n stride : Word}

def request (xs : List α) (cap n stride : Word) : Call α :=
  .vecTryReserve ⟨xs, cap.toNat⟩ n.toNat stride.toNat

def reply (xs : List α) (r : ByteReserve.Run Nat) : Reply α :=
  .reserved r.ok ⟨xs,r.state⟩

theorem formed (length : xs.length = len.toNat) (ordered : len ≤ cap) :
    Pre (request xs cap n stride) := by
  change (xs.length ≤ cap.toNat ∧ cap.toNat ≤ 2^64-1) ∧ n.toNat ≤ 2^64-1
  rw [length]
  exact ⟨⟨BitVec.le_def.mp ordered, by omega⟩,by omega⟩

private def plan (len cap n stride : Nat) (yes : Bool) : ByteReserve.Run Nat :=
  if len+n ≤ cap then ⟨true,cap,0⟩
  else if len+n ≤ limit stride then
    if yes then
      ⟨true,if cap ≤ limit stride / 2 ∧ cap*2 > len+n then cap*2 else len+n,1⟩
    else ⟨false,cap,1⟩
  else ⟨false,cap,0⟩

theorem planEq (ordered : len ≤ cap) (size : stride ≠ 0) (yes : Bool) :
    WideReserve.reserve len cap n stride yes =
    plan len.toNat cap.toNat n.toNat stride.toNat yes := by
  unfold WideReserve.reserve
  rw [WideReserve.agree _ _ _ _ ordered size]
  have low : limit stride.toNat ≤ 2^62 := Nat.div_le_self _ _
  have slots : WideReserve.slots stride.toNat = limit stride.toNat := rfl
  by_cases fits : len.toNat+n.toNat < 2^64
  · simp only [WideReserve.interpPlan,ByteReserve.checkedAdd,fits,if_true,slots,plan]
    by_cases room : len.toNat+n.toNat ≤ cap.toNat
    · rw [if_pos room,if_pos room]
    rw [if_neg room,if_neg room]
    by_cases grow : len.toNat+n.toNat ≤ limit stride.toNat
    · rw [if_pos grow,if_pos grow]
    rw [if_neg grow,if_neg grow]
  · have f : ¬ len.toNat+n.toNat ≤ cap.toNat := by omega
    have g : ¬ len.toNat+n.toNat ≤ limit stride.toNat := by omega
    simp [WideReserve.interpPlan,ByteReserve.checkedAdd,fits,plan,f,g]

theorem sameRun (length : xs.length = len.toNat) (ordered : len ≤ cap)
    (size : stride ≠ 0) (o : Oracle) (k : Nat) :
    let r := WideReserve.reserve len cap n stride (o k)
    run o k (request xs cap n stride) = some (reply xs r,k+r.attempts) := by
  dsimp only
  rw [planEq ordered size, ← length]
  change some (if xs.length+n.toNat ≤ cap.toNat then
      (Reply.reserved true ⟨xs,cap.toNat⟩,k)
    else if xs.length+n.toNat ≤ limit stride.toNat then
      if o k then
        (Reply.reserved true ⟨xs,if cap.toNat ≤ limit stride.toNat / 2 ∧
          cap.toNat*2 > xs.length+n.toNat then cap.toNat*2 else xs.length+n.toNat⟩,k+1)
      else (Reply.reserved false ⟨xs,cap.toNat⟩,k+1)
    else (Reply.reserved false ⟨xs,cap.toNat⟩,k)) = _
  unfold plan
  split
  · rfl
  split
  · split <;> rfl
  rfl

theorem exactReply {t : Ty} {s : String} {f : Func}
    (recorded : record t s .VecTryReserve = some f)
    (length : xs.length = len.toNat) (ordered : len ≤ cap)
    (size : stride ≠ 0) (o : Oracle) (k : Nat) :
    let op := request xs cap n stride
    let r := WideReserve.reserve len cap n stride (o k)
    Requires f op ∧ run o k op = some (reply xs r,k+r.attempts) ∧
    r.attempts = draws op ∧ Ensures f op (reply xs r) := by
  have pre := formed (n := n) (stride := stride) length ordered
  have eq := sameRun (n := n) length ordered size o k
  obtain ⟨a,b,h,post,count⟩ := run_spec pre o k
  rw [eq] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨(requires_iff (op := request xs cap n stride) recorded).mpr pre,eq,
    Nat.add_left_cancel count,(ensures_iff recorded pre).mpr post⟩

end Makoto.S1.Heap.Reservation
