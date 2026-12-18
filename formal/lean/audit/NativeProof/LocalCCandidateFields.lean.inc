import LocalCImages

/-!
The metadata in lookup_vector. Each occurrence of an unsigned field
uses a separate lvalue conversion. Equality permits either operand order.
Short-circuiting controls the last pointer conversion in CHECK. All three
field arguments to fprintf are evaluated again, in any of six orders.
-/
namespace NativeProof.LocalCCandidate
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Tree Policy Files Eval Ready Inserts)
open LocalCImages (Code Certified observe observeInserts observeSafe scalar)
open LocalCMove (Readable)
open LocalCTest (Permutation)

structure Fields where
  ptr : Nat
  len : Nat
  cap : Nat

def metadata (m : Memory) (addr : Nat) : Fields :=
  ⟨scalar m addr 8, scalar m (addr+8) 8, scalar m (addr+16) 8⟩

def Accept (w : Fields) :=
  w.len ≤ 8 ∧ w.len = w.cap ∧ (w.len = 0 ∨ w.ptr ≠ 0)

structure Header (m : Memory) (addr : Nat) : Prop where
  nonnull : addr ≠ 0
  aligned : addr % 8 = 0
  bound : addr+24 < 2^64
  live : Readable m addr 24
  checked : Accept (metadata m addr)

structure Payload (m : Memory) (addr : Nat) : Prop where
  bound : (metadata m addr).ptr + (metadata m addr).len < 2^64
  live : Readable m (metadata m addr).ptr (metadata m addr).len

structure Order where
  capFirst : Bool
  display : Permutation

def afterLength (addr : Nat) (k : Code) :=
  observe (addr+8) 8 fun n =>
    if n = 0 then k else observe addr 8 fun ptr => if ptr = 0 then .stop else k

def equal (rev : Bool) (addr : Nat) (k : Code) : Code :=
  if rev then
    observe (addr+16) 8 fun cap =>
    observe (addr+8) 8 fun len => if len = cap then k else .stop
  else
    observe (addr+8) 8 fun len =>
    observe (addr+16) 8 fun cap => if len = cap then k else .stop

def check (rev : Bool) (addr : Nat) (k : Code) : Code :=
  observe (addr+8) 8 fun len =>
    if len ≤ 8 then equal rev addr (afterLength addr k) else .stop

def pair (rev : Bool) (a b : Nat) (k : Nat → Nat → Code) :=
  if rev then observe b 8 fun y => observe a 8 fun x => k x y
  else observe a 8 fun x => observe b 8 fun y => k x y

def display (o : Permutation) (addr : Nat) (k : Fields → Code) :=
  match o.first3.val with
  | 0 => observe addr 8 fun x => pair o.reverse (addr+8) (addr+16) fun y z => k ⟨x,y,z⟩
  | 1 => observe (addr+8) 8 fun y => pair o.reverse addr (addr+16) fun x z => k ⟨x,y,z⟩
  | _ => observe (addr+16) 8 fun z => pair o.reverse addr (addr+8) fun x y => k ⟨x,y,z⟩

variable {m : Memory} {v : Visible} {p : Policy} {f g : Files}
  {addr a b n : Nat} {k : Code} {o : Order} {rev : Bool}

theorem words (live : Readable m addr 24) :
    Readable m addr 8 ∧ Readable m (addr+8) 8 ∧ Readable m (addr+16) 8 := by
  refine ⟨fun i hi => live i (by omega), ?_, ?_⟩
  · intro i hi
    rw [Nat.add_assoc]
    exact live (8+i) (by omega)
  · intro i hi
    rw [Nat.add_assoc]
    exact live (16+i) (by omega)

theorem probeReady {k : Nat → Code} (live : Readable m a n) :
    Ready p (observe a n k) m f ↔ Ready p (k (scalar m a n)) m f := by
  have ok := observeSafe (v := fun _ => true) (m := m) (addr := a) (n := n)
    (k := fun _ => .done ()) (p := p) (f := f) (g := f) live
    (fun _ => .done) ⟨.done, trivial, .done⟩
  obtain ⟨e, got, _⟩ := ok.ready
  have same : LocalCFrame.install m (.load a n) e = m := by
    funext j
    simp [LocalCFrame.install, LocalCFrame.target, LocalCFrame.inside]
  have image : LocalCTest.little e.reads = scalar m a n := by
    rw [(LocalCFrame.accesses got).2.1]
    rfl
  rw [observe, Ready, got]
  constructor
  · rintro ⟨_, eq, rest⟩
    cases eq
    rwa [same, image] at rest
  · intro rest
    exact ⟨e, rfl, by rwa [same, image]⟩

-- This is an equivalence on readable storage, including failed CHECKs.
theorem checkReady (live : Readable m addr 24) :
    Ready p (check rev addr k) m f ↔ Accept (metadata m addr) ∧ Ready p k m f := by
  obtain ⟨ptr, len, cap⟩ := words live
  rw [check, probeReady len]
  by_cases fits : scalar m (addr+8) 8 ≤ 8
  · rw [if_pos fits]
    have order :
        Ready p (equal rev addr (afterLength addr k)) m f ↔
          Ready p (if scalar m (addr+8) 8 = scalar m (addr+16) 8
            then afterLength addr k else .stop) m f := by
      cases rev <;> simp only [equal, Bool.false_eq_true, if_false, if_true,
        probeReady len, probeReady cap]
    rw [order]
    split
    · rename_i same
      rw [afterLength, probeReady len]
      split
      · rename_i empty
        simp only [Accept, metadata]
        exact ⟨fun x => ⟨⟨fits, same, .inl empty⟩, x⟩, fun h => h.2⟩
      · rename_i full
        rw [probeReady ptr]
        split
        · rename_i dead
          simp [Accept, metadata, dead, full, Ready]
        · rename_i good
          exact ⟨fun x => ⟨⟨fits, same, .inr good⟩, x⟩, fun h => h.2⟩
    · rename_i unequal
      simp [Accept, metadata, unequal, Ready]
  · rw [if_neg fits]
    simp [Accept, metadata, fits, Ready]

theorem checkInserts (added : Inserts v (.done ()) k) :
    Inserts v (.done ()) (check rev addr k) := by
  have rest : Inserts v (.done ()) (afterLength addr k) := by
    apply observeInserts
    intro n
    split
    · exact added
    · apply observeInserts
      intro ptr
      split
      · exact .stop
      · exact added
  apply observeInserts
  intro len
  split
  · unfold equal
    split <;> apply observeInserts <;> intro <;> apply observeInserts <;> intro <;> split
    all_goals first | exact rest | exact .stop
  · exact .stop

theorem checkSafe (ok : Header m addr) (tail : Certified v p m f k g) :
    Certified v p m f (check rev addr k) g := by
  obtain ⟨ptr, len, cap⟩ := words ok.live
  have test := ok.checked
  simp only [Accept, metadata] at test
  obtain ⟨small, same, available⟩ := test
  have rest : Certified v p m f (afterLength addr k) g := by
    apply observeSafe len
    · intro n
      split
      · exact tail.inserted
      · apply observeInserts
        intro q
        split
        · exact .stop
        · exact tail.inserted
    split
    · exact tail
    · rename_i nonzero
      apply observeSafe ptr
      · intro q
        split
        · exact .stop
        · exact tail.inserted
      rw [if_neg (available.resolve_left nonzero)]
      exact tail
  have pairSafe : Certified v p m f (equal rev addr (afterLength addr k)) g := by
    unfold equal
    split
    · apply observeSafe cap
      · intro _
        apply observeInserts
        intro _
        split
        · exact rest.inserted
        · exact .stop
      apply observeSafe len
      · intro _
        split
        · exact rest.inserted
        · exact .stop
      rw [if_pos same]
      exact rest
    · apply observeSafe len
      · intro _
        apply observeInserts
        intro _
        split
        · exact rest.inserted
        · exact .stop
      apply observeSafe cap
      · intro _
        split
        · exact rest.inserted
        · exact .stop
      rw [if_pos same]
      exact rest
  apply observeSafe len
  · intro _
    split
    · exact pairSafe.inserted
    · exact .stop
  rw [if_pos small]
  exact pairSafe

theorem pairInserts {k : Nat → Nat → Code} (all : ∀ x y, Inserts v (.done ()) (k x y)) :
    Inserts v (.done ()) (pair rev a b k) := by
  unfold pair
  split <;> exact observeInserts fun _ => observeInserts fun _ => all _ _

theorem pairSafe {k : Nat → Nat → Code} (first : Readable m a 8) (second : Readable m b 8)
    (all : ∀ x y, Inserts v (.done ()) (k x y))
    (tail : Certified v p m f (k (scalar m a 8) (scalar m b 8)) g) :
    Certified v p m f (pair rev a b k) g := by
  unfold pair
  split
  · exact observeSafe second (fun _ => observeInserts fun _ => all _ _)
      (observeSafe first (fun _ => all _ _) tail)
  · exact observeSafe first (fun _ => observeInserts fun _ => all _ _)
      (observeSafe second (fun _ => all _ _) tail)

theorem displayInserts {k : Fields → Code} {ord : Permutation}
    (all : ∀ w, Inserts v (.done ()) (k w)) :
    Inserts v (.done ()) (display ord addr k) := by
  unfold display
  split <;> exact observeInserts fun _ => pairInserts fun _ _ => all _

theorem displaySafe {k : Fields → Code} {ord : Permutation} (ok : Header m addr)
    (all : ∀ w, Inserts v (.done ()) (k w))
    (tail : Certified v p m f (k (metadata m addr)) g) :
    Certified v p m f (display ord addr k) g := by
  obtain ⟨ptr, len, cap⟩ := words ok.live
  unfold display
  split
  · exact observeSafe ptr (fun _ => pairInserts fun _ _ => all _)
      (pairSafe len cap (fun _ _ => all _) tail)
  · exact observeSafe len (fun _ => pairInserts fun _ _ => all _)
      (pairSafe ptr cap (fun _ _ => all _) tail)
  · exact observeSafe cap (fun _ => pairInserts fun _ _ => all _)
      (pairSafe ptr len (fun _ _ => all _) tail)

run_cmd do
  checkNativeProofAxioms ``words
  checkNativeProofAxioms ``probeReady
  checkNativeProofAxioms ``checkReady
  checkNativeProofAxioms ``checkInserts
  checkNativeProofAxioms ``checkSafe
  checkNativeProofAxioms ``pairInserts
  checkNativeProofAxioms ``pairSafe
  checkNativeProofAxioms ``displayInserts
  checkNativeProofAxioms ``displaySafe

end NativeProof.LocalCCandidate
