import LocalCEntryWrites

/-!
The table and owner projections start with evaluated operands. The
entry store reads the pointer and index back out of the table after
the guard. In the owner projection the postfix update computes the
actual destination of the 16-byte incoming pair.
-/
namespace NativeProof.LocalCEntry
open LocalCFrame (Memory Visible Byte inside window Cell)
open LocalCImages (Code)
open LocalCMove (Readable Public Writable)
open LocalCPrepare (Run Static Same Mapped Updated bump bumped mapped bumpInserts)
open LocalCInput (Write put putInserts)
open LocalCEvaluation (Policy Inserts)
open LocalCTableInit (Zero)
open LocalCHash (load loadInserts)
open LocalCLookupIO (seq)

def assignEntry (v : Visible) (a : Nat) (bs : List Byte) :=
  load v a 8 fun base =>
    load v (a+8) 8 fun j =>
      seq (put v (base+j*48) bs) (increase v a false)

def append (v : Visible) (a d : Nat) (bs : List Byte) :=
  seq (start v a d false) (load v (a+8) 8 fun len =>
    load v (a+16) 8 fun cap =>
      if len ≥ cap then .stop else assignEntry v a bs)

def record (v : Visible) (a id : Nat) (xs : List Byte) :=
  seq (start v a id true)
    (bump v (a+8) true fun old => put v (a+24+old*16) xs)

structure Written (v : Visible) (m u : Memory) (a h d : Nat) (bs : List Byte) : Prop where
  words : Words v u a h 1
  bytes : window u ⟨d,bs.length⟩ = bs.map Cell.byte
  map : Mapped m u
  frame : ∀ j, ¬inside ⟨a,24⟩ j → ¬inside ⟨d,bs.length⟩ j → u j = m j

variable {v : Visible} {m u t : Memory} {a h len n d id : Nat} {bs : List Byte}

theorem slotInserts (v : Visible) (a base j : Nat) (bs : List Byte) :
    let code := seq (put v (base+j*48) bs) (increase v a false)
    Inserts v code code :=
  LocalCHash.joinInserts (putInserts ..) (bumpInserts (k := fun _ => .done ()) (fun _ => .done))

theorem entryInserts (v : Visible) (a : Nat) (bs : List Byte) :
    Inserts v (assignEntry v a bs) (assignEntry v a bs) :=
  loadInserts fun base => loadInserts fun j => slotInserts v a base j bs

theorem appended (p : Policy) (s : Static v m) (addr : a+24 ≤ 8192)
    (empty : Zero m a 24) (small : d < 2^64) (apart : a+24 ≤ d)
    (pub : Public v d bs.length) (free : Writable m d bs.length) :
    ∃ u, Run v p (append v a d bs) m u ∧ Written v m u a d d bs := by
  obtain ⟨t,first,stamp⟩ := started p s addr small empty false
  obtain ⟨r,save,w⟩ := placed p pub (stamp.map.onRange free)
  have kept := stamp.words.after (w.same (Or.inl apart))
  obtain ⟨u,inc,words,bump⟩ := advanced p kept false
  have body : Run v p (assignEntry v a bs) t u := by
    apply Run.read stamp.words.head (fun base => loadInserts (fun j => slotInserts v a base j bs))
    apply Run.read stamp.words.length (fun j => slotInserts v a d j bs)
    exact save.thenDo inc
  refine ⟨u,first.thenDo ?_,words,
    w.preserved (bump.keep (by omega)),stamp.map.trans ((mapped w).trans bump.map),?_⟩
  · apply Run.read stamp.words.length
    · intro len
      apply loadInserts
      intro cap
      split
      · exact .stop
      · exact entryInserts ..
    apply Run.read stamp.words.capacity
    · intro cap
      split
      · exact .stop
      · exact entryInserts ..
    exact body
  intro j outside miss
  have same := bump.frame j (by simp only [inside] at outside ⊢; omega)
  exact same.trans ((w.frame j miss).trans (stamp.frame j outside))

theorem recorded (p : Policy) (s : Static v m) (bound : a+24+bs.length ≤ 8192)
    (empty : Zero m a 24) (small : id < 2^64) :
    ∃ u, Run v p (record v a id bs) m u ∧ Written v m u a id (a+24) bs := by
  obtain ⟨t,first,stamp⟩ := started p s (a := a) (by omega) small empty true
  obtain ⟨r,update,inc⟩ := bumped p stamp.words.length (by decide) true
  have final := s.after (stamp.map.trans update.map)
  obtain ⟨u,last,w⟩ := placed p (final.pub (a := a+24) (n := bs.length) (by omega))
    (final.space bound)
  have fields : Words v r a id 1 :=
    ⟨(update.keep (by omega)).wordAt stamp.words.head,update.got,
      (update.keep (by omega)).wordAt stamp.words.capacity⟩
  refine ⟨u,first.thenDo ?_,fields.after (w.same (Or.inl (Nat.le_refl _))),
    w.image,stamp.map.trans (update.map.trans (mapped w)),?_⟩
  · exact inc (k := fun old => put v (a+24+old*16) bs) (fun _ => putInserts ..) last
  intro j outside miss
  have same := update.frame j (by simp only [inside] at outside ⊢; omega)
  exact (w.frame j miss).trans (same.trans (stamp.frame j outside))

run_cmd do
  checkNativeProofAxioms ``slotInserts
  checkNativeProofAxioms ``entryInserts
  checkNativeProofAxioms ``appended
  checkNativeProofAxioms ``recorded

end NativeProof.LocalCEntry
