import HeapPrefixIndex
import HeapPrefixData

namespace NiuePay.HeapPrefixChecks
open HeapLayout HeapTransient HeapPrefix HeapPrefixData HeapPrefixIndex
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000
private theorem join (p : Nat → Bool) (n k total : Nat) (shape : total = n+k)
    (a : all p n = true) (b : all (fun i => p (n+i)) k = true) : all p total = true := by
  subst total
  induction k with
  | zero => exact a
  | succ k ih =>
    obtain ⟨y,x⟩ := Bool.and_eq_true_iff.mp b
    exact Bool.and_eq_true_iff.mpr ⟨y,ih x⟩

private theorem lifeOk0 : all (lifetime trace) 4096 = true := by decide +kernel
private theorem lifeOk4096 : all (fun x => lifetime trace (4096+x)) 4096 = true := by decide +kernel
private theorem lifeOk8192 : all (fun x => lifetime trace (8192+x)) 4096 = true := by decide +kernel
private theorem lifeOk12288 : all (fun x => lifetime trace (12288+x)) 195 = true := by decide +kernel
private theorem lifeOk : all (lifetime trace) 12483 = true := (join (lifetime trace) 12288 195 12483 (by decide) (join (lifetime trace) 8192 4096 12288 (by decide) (join (lifetime trace) 4096 4096 8192 (by decide) lifeOk0 lifeOk4096) lifeOk8192) lifeOk12288)

private theorem opOk0 : all (operation trace) 4096 = true := by decide +kernel
private theorem opOk4096 : all (fun x => operation trace (4096+x)) 4096 = true := by decide +kernel
private theorem opOk8192 : all (fun x => operation trace (8192+x)) 4096 = true := by decide +kernel
private theorem opOk12288 : all (fun x => operation trace (12288+x)) 4096 = true := by decide +kernel
private theorem opOk16384 : all (fun x => operation trace (16384+x)) 4096 = true := by decide +kernel
private theorem opOk20480 : all (fun x => operation trace (20480+x)) 4096 = true := by decide +kernel
private theorem opOk24576 : all (fun x => operation trace (24576+x)) 4096 = true := by decide +kernel
private theorem opOk28672 : all (fun x => operation trace (28672+x)) 2848 = true := by decide +kernel
private theorem opOk : all (operation trace) 31520 = true := (join (operation trace) 28672 2848 31520 (by decide) (join (operation trace) 24576 4096 28672 (by decide) (join (operation trace) 20480 4096 24576 (by decide) (join (operation trace) 16384 4096 20480 (by decide) (join (operation trace) 12288 4096 16384 (by decide) (join (operation trace) 8192 4096 12288 (by decide) (join (operation trace) 4096 4096 8192 (by decide) opOk0 opOk4096) opOk8192) opOk12288) opOk16384) opOk20480) opOk24576) opOk28672)

private theorem nodeOk0 : all (validNode trace wire) 4096 = true := by decide +kernel
private theorem nodeOk4096 : all (fun x => validNode trace wire (4096+x)) 3901 = true := by decide +kernel
private theorem nodeOk : all (validNode trace wire) 7997 = true := (join (validNode trace wire) 4096 3901 7997 (by decide) nodeOk0 nodeOk4096)

private theorem chunkOk0 : all (validChunk trace wire) 4096 = true := by decide +kernel
private theorem chunkOk4096 : all (fun x => validChunk trace wire (4096+x)) 4096 = true := by decide +kernel
private theorem chunkOk8192 : all (fun x => validChunk trace wire (8192+x)) 4096 = true := by decide +kernel
private theorem chunkOk12288 : all (fun x => validChunk trace wire (12288+x)) 4096 = true := by decide +kernel
private theorem chunkOk16384 : all (fun x => validChunk trace wire (16384+x)) 4096 = true := by decide +kernel
private theorem chunkOk20480 : all (fun x => validChunk trace wire (20480+x)) 4096 = true := by decide +kernel
private theorem chunkOk24576 : all (fun x => validChunk trace wire (24576+x)) 4096 = true := by decide +kernel
private theorem chunkOk28672 : all (fun x => validChunk trace wire (28672+x)) 2848 = true := by decide +kernel
private theorem chunkOk : all (validChunk trace wire) 31520 = true := (join (validChunk trace wire) 28672 2848 31520 (by decide) (join (validChunk trace wire) 24576 4096 28672 (by decide) (join (validChunk trace wire) 20480 4096 24576 (by decide) (join (validChunk trace wire) 16384 4096 20480 (by decide) (join (validChunk trace wire) 12288 4096 16384 (by decide) (join (validChunk trace wire) 8192 4096 12288 (by decide) (join (validChunk trace wire) 4096 4096 8192 (by decide) chunkOk0 chunkOk4096) chunkOk8192) chunkOk12288) chunkOk16384) chunkOk20480) chunkOk24576) chunkOk28672)

private theorem combine (h : History) (w : Wire) (l m n : Nat)
    (hl : l = h.count) (hm : m = h.length) (hn : n = w.count)
    (first : decide (offset h w 0 = 0) = true)
    (a : all (lifetime h) l = true) (b : all (operation h) m = true)
    (c : all (validNode h w) n = true) (d : all (validChunk h w) m = true) :
    acceptTrace h = true ∧ valid h w = true := by
  subst l m n
  exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨first,c⟩,d⟩⟩

private theorem certificate : acceptTrace trace = true ∧ valid trace wire = true :=
  combine trace wire 12483 31520 7997 rfl rfl rfl (by decide) lifeOk opOk nodeOk chunkOk
theorem checked : acceptTrace trace = true := certificate.1
theorem complete : valid trace wire = true := certificate.2
#print axioms checked
#print axioms complete
end NiuePay.HeapPrefixChecks
