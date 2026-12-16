import PushHeaders
import PushPayload

/-!
The bounded caller reserves 768 bytes, including the saves. Its adapter
and batch extend the stack by 160 and 144 bytes. Permit payloads on
either side of the resulting interval, and use the entire capacity of
each buffer, even after a short batch.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option format.width 200

structure Layout (sp : Word) (v : Vectors) (b : Bases) : Prop where
  room : 304 ≤ sp.toNat
  fit : sp.toNat + 768 ≤ 2^64
  aligned : sp.toNat % 16 = 0
  away : ∀ c, c < 8 → (allocation v b c).stop ≤ sp.toNat - 304 ∨ sp.toNat + 768 ≤ (b c).toNat

variable {sp : Word} {v w : Vectors} {b : Bases} {m post : Memory} {y : Regs}

theorem Layout.transfer (l : Layout sp v b)
    (cap : ∀ c, c < 8 → (w c).cap = (v c).cap) : Layout sp w b := by
  refine ⟨l.room,l.fit,l.aligned,?_⟩
  intro c hc
  rw [allocation,cap c hc]
  exact l.away c hc

theorem Layout.position (l : Layout sp v b) {i : Nat} (hi : i < 768) :
    (offset sp i).toNat = sp.toNat + i := by
  have bound := l.fit
  exact Bytes.offsetExact (by omega)

theorem Layout.frame (l : Layout (y 31) v b) : Frame y :=
  ⟨Nat.le_trans (by decide) l.room,l.aligned⟩

theorem Layout.sep (l : Layout (y 31) v b) (record : y 0 = offset (y 31) 128) :
    (area y).separate (totalsArea (y 0)) := by
  left
  change (area y).stop ≤ (y 0).toNat
  rw [l.frame.fit,record,l.position (by decide)]
  omega

theorem Layout.header (l : Layout (y 31) v b) (ref : y 1 = offset (y 31) 224) :
    (ClosureMemory.vectorArea (y 1)).separate (area y) := by
  right
  change (area y).stop ≤ (y 1).toNat
  rw [l.frame.fit,ref,l.position (by decide)]
  omega

theorem Layout.mirrors (l : Layout sp v b) (old : Pusher.Mirrors m v b)
    (change : ∀ q : Word, (q.toNat < sp.toNat - 304 ∨ sp.toNat ≤ q.toNat) →
      ¬(totalsArea (offset sp 128)).contains q → post q = m q) :
    Pusher.Mirrors post v b := by
  intro c hc q hit
  have sep := l.away c hc
  have left : (b c).toNat ≤ q.toNat := hit.1
  have right := hit.2
  refine (change q (by omega) ?_).trans (old c hc q hit)
  change ¬((offset sp 128).toNat ≤ q.toNat ∧ q.toNat < (offset sp 128).toNat + 96)
  rw [l.position (by decide)]
  omega

theorem Layout.headers (l : Layout sp v b) (old : Pusher.LiveHeaders m (offset sp 224) v b)
    (change : ∀ q : Word, (q.toNat < sp.toNat - 304 ∨ sp.toNat ≤ q.toNat) →
      ¬(totalsArea (offset sp 128)).contains q → post q = m q) :
    Pusher.LiveHeaders post (offset sp 224) v b := by
  have kept (k : Nat) (hk : k < 192) :
      post (offset (offset sp 224) k) = m (offset (offset sp 224) k) := by
    have loc : (offset (offset sp 224) k).toNat = sp.toNat + (224 + k) := by
      rw [show offset (offset sp 224) k = offset sp (224 + k) by
        simp [offset,BitVec.ofNat_add,BitVec.add_assoc]]
      exact l.position (by omega)
    apply change
    · right
      omega
    change ¬((offset sp 128).toNat ≤ _ ∧ _ < (offset sp 128).toNat + 96)
    rw [l.position (by decide)]
    omega
  refine ⟨old.fit,old.aligned,?_,?_,?_⟩
  · intro c hc i hi
    exact (kept _ (by omega)).trans (old.capacities c hc i hi)
  · intro c hc i hi
    exact (kept _ (by omega)).trans (old.data c hc i hi)
  · intro c hc i hi
    exact (kept _ (by omega)).trans (old.sizes c hc i hi)

#print axioms Layout.transfer
#print axioms Layout.position
#print axioms Layout.frame
#print axioms Layout.sep
#print axioms Layout.header
#print axioms Layout.mirrors
#print axioms Layout.headers
end NiuePay.A64.Deferred.Capture.Projection.Bridge
