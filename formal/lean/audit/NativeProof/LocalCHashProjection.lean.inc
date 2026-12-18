import LocalCHashBucket

/-!
Coverage in both directions for the order of the retained reads.
Removing the inserted index argument gives a legal original order.
Conversely, evaluating that argument first extends every legal original
order. The projected computation contains no observer branch or clock.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Visible Memory)
open LocalCInterleave (legal ordered Values put)
open LocalCImages (Code)
open LocalCEvaluation (Inserts Eval Ready Policy Files chain)
open LocalCTransferLog (Clock)
open LocalCGuardLog (Lookup)
open LocalCCandidate (metadata Order)
open LocalCBucket (Checks Member members)
open LocalCLookupIO (seq)

def operands : List Occ := [.slot, .ptr, .ix, .byte]

def dependencies : Occ → List Occ
  | .byte => [.ptr, .ix]
  | _ => []

def removeArg (xs : List Occ) := xs.filter (· != .arg)

variable {xs prev : List Occ} {s : Slots} {l : Storage} {v : Visible}
  {c : Clock} {m : Memory}

theorem removeOrdered (valid : ordered needs prev xs = true) :
    ordered dependencies (removeArg prev) (removeArg xs) = true := by
  induction xs generalizing prev with
  | nil => rfl
  | cons j xs ih =>
    obtain ⟨ready,rest⟩ := Bool.and_eq_true_iff.mp valid
    have tail := ih rest
    by_cases arg : j = .arg
    · subst j
      simpa [removeArg] using tail
    · have keep (ys : List Occ) : removeArg (j::ys) = j::removeArg ys := by
        simp [removeArg,arg]
      rw [keep] at tail ⊢
      refine Bool.and_eq_true_iff.mpr ⟨?_,tail⟩
      apply List.all_eq_true.mpr
      intro z hz
      have use : z ∈ needs j ∧ z ≠ Occ.arg := by
        cases j <;> simp [dependencies,needs] at hz ⊢
        rcases hz with rfl | rfl <;> simp
      exact List.contains_iff_mem.mpr (List.mem_filter.mpr
        ⟨List.contains_iff_mem.mp (List.all_eq_true.mp ready z use.1),by simp [use.2]⟩)

theorem projected (valid : legal labels needs xs = true) :
    legal operands dependencies (removeArg xs) = true := by
  obtain ⟨perm,go⟩ := Bool.and_eq_true_iff.mp valid
  have same := (List.isPerm_iff.mp perm).filter (· != .arg)
  exact Bool.and_eq_true_iff.mpr ⟨List.isPerm_iff.mpr same,removeOrdered go⟩

theorem liftOrdered (valid : ordered dependencies prev xs = true) :
    ordered needs (prev ++ [.arg]) xs = true := by
  induction xs generalizing prev with
  | nil => rfl
  | cons j xs ih =>
    obtain ⟨ready,rest⟩ := Bool.and_eq_true_iff.mp valid
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih rest⟩
    apply List.all_eq_true.mpr
    intro z hz
    have use : z ∈ dependencies j ∨ z = Occ.arg := by
      cases j <;> simp [dependencies,needs] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp
    apply List.contains_iff_mem.mpr
    rw [List.mem_append]
    exact use.imp (fun h => List.contains_iff_mem.mp (List.all_eq_true.mp ready z h))
      (fun h => by simp [h])

theorem extended (valid : legal operands dependencies xs = true) :
    legal labels needs (.arg :: xs) = true ∧ removeArg (.arg::xs) = xs := by
  obtain ⟨perm,go⟩ := Bool.and_eq_true_iff.mp valid
  have order := List.isPerm_iff.mp perm
  have moved : List.Perm (.arg::operands) labels := List.isPerm_iff.mp (by decide)
  refine ⟨Bool.and_eq_true_iff.mpr ⟨List.isPerm_iff.mpr ((order.cons .arg).trans moved),
    Bool.and_eq_true_iff.mpr ⟨rfl, liftOrdered go⟩⟩,?_⟩
  have eq : removeArg xs = xs := by
    apply List.filter_eq_self.mpr
    intro j hj
    have mem := order.mem_iff.mp hj
    cases j <;> simp [operands] at mem ⊢
  simpa [removeArg] using eq

def originalReads (v : Visible) (s : Slots) (k : Nat → Code) :
    List Occ → Values Occ → Code
  | [], r => k ((3*r .slot + r .byte) % 4)
  | j::js, r =>
    load v (address s r j) (width j) fun n => originalReads v s k js (put r j n)

theorem readProjection (v : Visible) (c : Clock) (s : Slots) (k : Nat → Code)
    (xs : List Occ) :
    body v c true false s xs k = originalReads v s k (removeArg xs) (fun _ => 0) := by
  have aux : ∀ js r w, (∀ j, j ≠ Occ.arg → r j = w j) →
      reads v c true false s k js r = originalReads v s k (removeArg js) w := by
    intro js
    induction js with
    | nil =>
      intro r w same
      rw [reads, same .slot (by decide), same .byte (by decide)]
      rfl
    | cons j js ih =>
      intro r w same
      rw [reads,fetch]
      by_cases arg : j = .arg
      · subst j
        have erase : removeArg (.arg::js) = removeArg js := by simp [removeArg]
        rw [erase, if_pos rfl, if_neg (by decide)]
        apply ih
        intro a ha
        simp only [put, if_neg ha, same a ha]
      · have keep : removeArg (j::js) = j :: removeArg js := by simp [removeArg,arg]
        have equal : address s r j = address s w j := by
          cases j <;> simp [address, same .ptr (by decide), same .ix (by decide)]
        rw [keep, originalReads, if_neg arg, equal]
        apply congrArg (load v (address s w j) (width j))
        funext x
        simp only [Bool.false_eq_true, and_false, if_false]
        apply ih
        intro a ha
        simp only [put, same a ha]
  exact aux xs _ _ (fun _ _ => rfl)

structure PlainOrder where
  rev : Nat → Bool
  order : Nat → List Occ
  valid : ∀ n, legal operands dependencies (order n) = true
  checks : Checks

def insertArgument (r : PlainOrder) (q : Order) (fields : List Member) (perm : fields.Perm members) :
    Plan :=
  ⟨q,⟨r.rev, fun n => .arg :: r.order n, fun n => (extended (r.valid n)).1⟩,fields,perm,r.checks⟩

def project (o : Plan) : PlainOrder :=
  ⟨o.hash.rev, fun n => removeArg (o.hash.order n), fun n => projected (o.hash.valid n), o.checks⟩

theorem lifting (r : PlainOrder) (q : Order) (fields : List Member) (perm : fields.Perm members) :
    project (insertArgument r q fields perm) = r := by
  have same : (fun n => removeArg (.arg::r.order n)) = r.order :=
    funext fun n => (extended (r.valid n)).2
  simp only [project, insertArgument, same]

def originalLoop (v : Visible) (s : Slots) (r : PlainOrder) : Nat → Code
  | 0 => test v s (r.rev 0) fun more => if more then .stop else .done ()
  | n+1 =>
    test v s (r.rev (n+1)) fun more =>
      if more then
        originalReads v s (fun x =>
          perform v (write s.slot x) fun _ =>
          perform v (increment s.index) fun _ => originalLoop v s r n)
          (r.order (n+1)) (fun _ => 0)
      else .done ()

def retained (v : Visible) (s : Slots) (l : Storage) (r : PlainOrder) :=
  let start := perform v (write s.slot 0) fun _ =>
    perform v (write s.index 0) fun _ => originalLoop v s r 8
  let before := chain (fun _ => LocalCBucket.check v r.checks l.before l.current)
    (chain (LocalCAggregate.store l.before) (LocalCBucket.original v l.table s.slot))
  seq start (seq (ownerInit v s l) before)

theorem loopProjection (v : Visible) (c : Clock) (s : Slots) (o : Plan) (n : Nat) :
    loop v c true false s o.hash n = originalLoop v s (project o) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop,originalLoop,ih,readProjection]
    rfl

theorem programProjection (v : Visible) (c : Clock) (s : Slots) (l : Storage) (o : Plan) :
    plain v c s l o = retained v s l (project o) := by
  unfold plain original execute
  rw [loopProjection]
  rfl

theorem everyOrder (p : Policy) (f : Files) (r : PlainOrder)
    (q : Order) (fields : List Member) (perm : fields.Perm members)
    (ok : Lookup c true) (fresh : c.row = 1 → f 5 = LocalStdioEffects.initial 5)
    (env : Entry v m s) (table : Tables v m s l (selected m s).val) :
    let obs := measured v c s l (insertArgument r q fields perm)
    Inserts v (retained v s l r) obs ∧ Ready p obs m f ∧
    ∃ u es, Eval p (retained v s l r) m f () u f es ∧
      Eval p obs m f () u (files p m f c s l) es ∧
      es.length = 15 + 8 * (metadata m s.key).len ∧ Final v m u s l (selected m s).val := by
  have run := LocalCHash.prefix p f (insertArgument r q fields perm) ok fresh env table
  rw [programProjection, lifting] at run
  exact run

run_cmd do
  checkNativeProofAxioms ``removeOrdered
  checkNativeProofAxioms ``projected
  checkNativeProofAxioms ``liftOrdered
  checkNativeProofAxioms ``extended
  checkNativeProofAxioms ``readProjection
  checkNativeProofAxioms ``lifting
  checkNativeProofAxioms ``loopProjection
  checkNativeProofAxioms ``programProjection
  checkNativeProofAxioms ``everyOrder

end NativeProof.LocalCHash
