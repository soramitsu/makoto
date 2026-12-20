import LocalCGrantFresh

/-!
allocate(1,48) after lookup, with a continuation for the actual
pointer result. Count, nonzero size, and the bound 48 ≤ 48 * MAX_CHAIN
are constants for this branch. Evaluate the two remaining guards in
their short-circuit order. Even refusal consumes the request. Only a
grant can write bucket_id or advance the live registry and event clock.
-/
namespace NativeProof.LocalCGrant
open LocalCFrame (Memory Visible inside)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Counts Static Run Mapped Same block event assign assigned
  Updated assignInserts Untouched)
open LocalCCalloc (Grant)
open LocalCImages (Code)
open LocalCHash (load loadInserts joinInserts)
open LocalCLookupIO (seq)
open LocalCTest (word)
open LocalCMove (Writable)

def finish (v : Visible) (k : Nat → Code) (b : Nat) :=
  load v (b+16) 8 fun id =>
    seq (assign v 7040 id) (load v b 8 k)

def attempt (v : Visible) (k : Nat → Code) :=
  load v 6976 8 fun refused =>
    if refused = 1 then k 0 else withFresh v (finish v k)

def allocate (v : Visible) (k : Nat → Code) :=
  load v 880 4 fun inside =>
    if inside = 0 then .stop else
    load v 7032 8 fun size =>
      if size = 0 then seq (assign v 7032 48) (attempt v k) else .stop

variable {m u t : Memory} {v : Visible} {i refused : Nat} {k : Nat → Code}

theorem finishInserts (cont : ∀ a, Inserts v (k a) (k a)) (b : Nat) :
    Inserts v (finish v k b) (finish v k b) :=
  loadInserts fun _ => joinInserts (assignInserts ..) (loadInserts cont)

private theorem branches (cont : ∀ a, Inserts v (k a) (k a)) (r : Nat) :
    let q := if r = 1 then k 0 else withFresh v (finish v k)
    Inserts v q q := by
  dsimp only
  split
  · exact cont _
  · exact withFreshInserts (finishInserts cont)

private theorem requestInserts (cont : ∀ a, Inserts v (k a) (k a)) (size : Nat) :
    let q := if size = 0 then seq (assign v 7032 48) (attempt v k) else .stop
    Inserts v q q := by
  dsimp only
  split
  · exact joinInserts (assignInserts ..) (loadInserts (branches cont))
  · exact .stop

private theorem insideInserts (cont : ∀ a, Inserts v (k a) (k a)) (x : Nat) :
    let q := if x = 0 then .stop else
      load v 7032 8 fun size =>
        if size = 0 then seq (assign v 7032 48) (attempt v k) else .stop
    Inserts v q q := by
  dsimp only
  split
  · exact .stop
  · exact loadInserts (requestInserts cont)

theorem allocateInserts (cont : ∀ a, Inserts v (k a) (k a)) :
    Inserts v (allocate v k) (allocate v k) :=
  loadInserts (insideInserts cont)

private theorem requested (p : Policy) (s : Static v m)
    (active : word v m 880 4 = some 1) (empty : word v m 7032 8 = some 0)
    (atIndex : word v m 6976 8 = some refused) :
    ∃ u, Updated v m u 7032 48 ∧ ∀ {k : Nat → Code} {t}, (∀ a, Inserts v (k a) (k a)) →
      Run v p (if refused = 1 then k 0 else withFresh v (finish v k)) u t →
      Run v p (allocate v k) m t := by
  obtain ⟨u,write,w⟩ := assigned (a := 7032) (x := 48) p s (by decide) (by decide)
  refine ⟨u,w,?_⟩
  intro k t add next
  have index := (w.keep (b := 6976) (n := 8) (by decide)).wordAt atIndex
  have body : Run v p (attempt v k) u t := Run.read index (branches add) next
  apply Run.read active (insideInserts add)
  exact Run.read empty (requestInserts add) (write.thenDo body)

theorem refusedRun (p : Policy) (counts : Counts v m i)
    (active : word v m 880 4 = some 1) (empty : word v m 7032 8 = some 0)
    (atIndex : word v m 6976 8 = some 1) :
    ∃ u, Updated v m u 7032 48 ∧ ∀ {k : Nat → Code} {t}, (∀ a, Inserts v (k a) (k a)) →
      Run v p (k 0) u t → Run v p (allocate v k) m t :=
  requested p counts.s active empty atIndex

structure Success (v : Visible) (m u : Memory) (i : Nat) : Prop where
  counts : Counts v u (i+1)
  registered : Block v u i
  recorded : Recorded u i
  id : word v u 7040 8 = some (i+1)
  request : word v u 7032 8 = some 48
  space : Writable u 8208 48
  zero : ∀ j, j < 48 → u (8208+j) = .byte 0
  map : Mapped m u
  frame : ∀ j, Untouched i j → (j < 7032 ∨ 7048 ≤ j) → (j < 8208 ∨ 8256 ≤ j) → u j = m j

theorem granted (p : Policy) (counts : Counts v m i) (idx : i ≤ 2)
    (active : word v m 880 4 = some 1) (empty : word v m 7032 8 = some 0)
    (atIndex : word v m 6976 8 = some refused) (ok : refused ≠ 1)
    (grant : Grant v m 8208 48) :
    ∃ u, Success v m u i ∧ ∀ {k : Nat → Code} {t}, (∀ a, Inserts v (k a) (k a)) →
      Run v p (k 8208) u t → Run v p (allocate v k) m t := by
  obtain ⟨b,start,req⟩ := requested p counts.s active empty atIndex
  have old : Counts v b i := ⟨counts.s.after start.map,
    (start.keep (by decide)).wordAt counts.live,
    (start.keep (by decide)).wordAt counts.serial,
    (start.keep (by decide)).wordAt counts.tick⟩
  have free : Grant v b 8208 48 := by
    refine ⟨grant.base,grant.nonempty,grant.bound,grant.exposed,?_⟩
    intro j hj
    rw [start.frame _ (by simp only [inside];omega)]
    exact grant.unused _ hj
  obtain ⟨c,_,created,alloc⟩ := freshRun p old idx free
  obtain ⟨u,write,last⟩ := assigned (a := 7040) (x := i+1) p created.counts.s (by decide) (by omega)
  have endBlock : block i + 24 ≤ 7040 := by unfold block;omega
  have endEvent : event i + 32 ≤ 7040 := by unfold event;omega
  have reg := created.registered.keep (last.keep (by omega))
  have saved : Same b c 7032 8 := by
    intro j hj
    apply created.frame
    · unfold Untouched block event
      omega
    · omega
  refine ⟨u,⟨⟨created.counts.s.after last.map,
    (last.keep (by decide)).wordAt created.counts.live,
    (last.keep (by decide)).wordAt created.counts.serial,
    (last.keep (by decide)).wordAt created.counts.tick⟩,
    reg,created.recorded.keep (last.keep (by omega)),last.got,
    (saved.trans (last.keep (by decide))).wordAt start.got,last.map.onRange created.space,
    ?_,start.map.trans (created.map.trans last.map),?_⟩,?_⟩
  · intro j hj
    rw [last.frame _ (by simp only [inside];omega)]
    exact created.zero _ hj
  · intro j keep words outside
    rw [last.frame _ (by simp only [inside];omega),created.frame _ keep outside,
      start.frame _ (by simp only [inside];omega)]
  · intro k t add next
    apply req add
    rw [if_neg ok]
    apply alloc (finishInserts add)
    apply Run.read created.registered.identity
    · exact fun _ => joinInserts (assignInserts ..) (loadInserts add)
    exact write.thenDo (Run.read reg.pointer add next)

run_cmd do
  checkNativeProofAxioms ``finishInserts
  checkNativeProofAxioms ``allocateInserts
  checkNativeProofAxioms ``refusedRun
  checkNativeProofAxioms ``granted

end NativeProof.LocalCGrant
