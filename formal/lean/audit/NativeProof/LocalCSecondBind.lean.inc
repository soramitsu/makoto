import LocalCSecondDropState
import LocalCSecondInsert

/-!
Bind the generated pair after the failed request and recover its two
headers. Derive readability of all registry bytes that compaction
will need from the corresponding live input objects.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte Cell window inside)
open LocalCPrepare (Run Static Same block used count putRun mapped Command)
open LocalCMove (Readable)
open LocalCTest (word)
open LocalCDispatch (image separate)
open LocalCInput (descriptor put Write)
open LocalCEvaluation (Policy)
open LocalCReuse (Plan Place Object)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

variable {v : Visible} {m t u : Memory} {key val bs : List Byte} {base a b i id dst x : Nat}
  {c : Command}

theorem vectorRead (s : Static v m) (bound : a+24 ≤ 8192) (place : Place i bs)
    (size : bs.length ≤ 8) (data : window m ⟨a,(descriptor i bs.length).length⟩ =
      (descriptor i bs.length).map Cell.byte) : Vector v m a i bs := by
  have len : bs.length < 2^64 := Nat.lt_of_le_of_lt size (by decide)
  have w : Write m m a (descriptor i bs.length) := ⟨data,fun _ _ => rfl⟩
  have pointer : i < 2^64 := by
    by_cases nil : bs = []
    · rw [place.null nil];decide
    have hi := place.range nil
    omega
  obtain ⟨live,fields⟩ := w.header pointer len
  obtain ⟨p,_,c⟩ := LocalCCandidate.words live
  have pub := s.pub (a := a) (n := 8) (by omega)
  have endPub := s.pub (a := a+16) (n := 8) (by omega)
  exact ⟨live,(LocalCAggregate.publicWord pub p).trans
    (congrArg some (congrArg LocalCCandidate.Fields.ptr fields)),
    (LocalCAggregate.publicWord endPub c).trans
    (congrArg some (congrArg LocalCCandidate.Fields.cap fields)),size⟩


def bindPair (v : Visible) (a b : Nat) (key val : List Byte) := put v 4096 (pair a b key val)

theorem actual (call : Call v m base a b c) (fail : Denied v m t) :
    pair a b c.key c.val = image t 24 ++ image t 7008 := by
  have same {d : Nat} (hi : d+24 ≤ 7032) : image t d = image m d := by
    have h : LocalCHash.Same m t d 24 := fun _ _ => fail.frame _ (by omega)
    rw [image,image,h.image]
  rw [same (by decide),same (by decide),copied call.registry.left,copied call.registry.right,pair]

def Stable (m u : Memory) := ∀ j, (j < 4096 ∨ 4144 ≤ j) → (j < 7032 ∨ 7040 ≤ j) → u j = m j

theorem Stable.range (h : Stable m u) {x n : Nat}
    (ok : (x+n ≤ 4096 ∨ 4144 ≤ x) ∧ (x+n ≤ 7032 ∨ 7040 ≤ x)) :
    Same m u x n := fun _ _ => h _ (by omega) (by omega)

theorem Stable.slot (h : Stable m u) (obj : Object v m i base x id dst bs)
    (idx : i < 2) (ne : bs ≠ []) : Slot v u i base x bs.length := by
  have f := (obj.active ne).registered
  have range := obj.place.range ne
  exact ⟨(h.range (by unfold block;omega)).wordAt f.pointer,
    (h.range (by unfold block;omega)).wordAt f.size,
    (h.range (by unfold block;omega)).wordAt f.identity,range,(h.range (by omega)).live obj.bytes⟩

theorem start (p : Policy) (call : Call v m base a b c) (fail : Denied v m t)
    (plan : Plan a b c.key c.val) :
    ∃ u, Run v p (bindPair v a b c.key c.val) t u ∧ Start v u base a b c.key c.val ∧
      ∀ j, j < 4096 ∨ 4144 ≤ j → u j = t j := by
  obtain ⟨u,run,w⟩ := putRun p fail.stat 4096 (pair a b c.key c.val) (by rw [width];decide)
  have frame (j : Nat) (ok : j < 4096 ∨ 4144 ≤ j) : u j = t j :=
    w.frame _ (by simp only [inside,width];omega)
  have h : Stable m u := fun j lo hi => (frame j lo).trans (fail.frame j hi)
  have stat := fail.stat.after (mapped w)
  have idx : used 0 c.key < 2 := by unfold used;split <;> decide
  have live := w.live
  rw [width] at live
  have bytes := w.image
  rw [pair] at bytes
  obtain ⟨k,r⟩ := separate (a := 4096) (t := u)
    (xs := descriptor a c.key.length) (ys := descriptor b c.val.length) bytes
  rw [LocalCInput.width a c.key.length] at r
  have reg := call.registry
  have old := reg.ids.counts
  have bound := limit c.key c.val
  refine ⟨u,run,⟨plan,⟨stat,bound,Nat.zero_le _,(h.range (by decide)).wordAt call.row,
    (h.range (by decide)).wordAt call.active,(h.range (by decide)).wordAt old.live,
    (h.range (by decide)).wordAt old.serial,(h.range (by decide)).wordAt call.drops,
    (h.range (by decide)).wordAt old.tick,?_⟩,live,
    vectorRead stat (by decide) plan.keyAt reg.left.limit k,
    vectorRead stat (by decide) plan.valAt reg.right.limit r,
    h.slot reg.left (by decide),?_⟩,frame⟩
  · intro j hj
    exact (h.range (by unfold block;omega)).live (blocks reg hj)
  · have serial : base + used 0 c.key = used base c.key := by unfold used;split <;> omega
    rw [serial]
    exact h.slot reg.right idx

run_cmd do
  checkNativeProofAxioms ``vectorRead
  checkNativeProofAxioms ``actual
  checkNativeProofAxioms ``Stable.range
  checkNativeProofAxioms ``Stable.slot
  checkNativeProofAxioms ``start

end NativeProof.LocalCSecond
