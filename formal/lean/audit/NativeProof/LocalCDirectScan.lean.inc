import LocalCDirectSearch
import LocalCBucketCheck

/-!
The retained while loop. There are at most eight candidates and one
additional guard. Every guard loads at, c and c->len. A break skips the
increment and the next guard. The schedule may change on each iteration.
The fuel bound is discharged from the input length. At zero fuel a true
guard stops without a result.
-/
namespace NativeProof.LocalCSearch
open LocalCFrame (Visible Memory Effect)
open LocalCEvaluation (Tree Files Event Policy Eval Ready Inserts matchesFiles chain)
open LocalCMoveArgs (Emits pair loads)
open LocalCTransferLog (Clock)
open LocalCGuardLog (Lookup Difference)
open LocalCHash (increment)
open LocalCCandidate (entry)
open LocalCDecision (data)
open LocalCLookupIO (appendEval)
open LocalCTest (word)

structure Config where
  clock : Clock
  live : Bool
  delta : Difference
  schedule : Nat → Order

structure Good (r : Config) : Prop where
  ok : Lookup r.clock r.live
  different : ∀ a b, a ≠ b → r.delta a b ≠ 0

abbrev Code := Tree Unit

def step (s : Slots) (rest : Code) (hit : Bool) : Code :=
  if hit then .done () else .access (increment s.i) (fun _ => rest)

def body (v : Visible) (r : Config) (s : Slots) (o : Order) (audit : Bool) (rest : Code) :=
  chain (step s rest) (if audit then logged v o s r.clock r.live r.delta else plain v o s)

def test (v : Visible) (s : Slots) (o : Order) (next : Code) : Code :=
  (LocalCBucket.guard o.guard s.i s.owner).emit v fun go => if go then next else .done ()

def loop (v : Visible) (r : Config) (s : Slots) (audit : Bool) : Nat → Code
  | 0 => test v s (r.schedule 0) .stop
  | k+1 => test v s (r.schedule (k+1))
      (body v r s (r.schedule (k+1)) audit (loop v r s audit k))

def search (v : Visible) (r : Config) (s : Slots) (audit : Bool) :=
  Tree.access (LocalCHash.write s.i 0) fun _ => loop v r s audit 8

def equal (m : Memory) (s : Slots) (base j : Nat) :=
  data m (entry base j) = data m s.q

structure First (m : Memory) (s : Slots) (base n start stop : Nat) : Prop where
  bounds : start ≤ stop ∧ stop ≤ n
  skipped : ∀ j, start ≤ j → j < stop → ¬ equal m s base j
  found : stop < n → equal m s base stop

variable {v : Visible} {m u t : Memory} {s : Slots} {r : Config} {p : Policy} {f g : Files}
  {base ptr n j k : Nat} {a b : Code}

theorem testInserts (s : Slots) (o : Order) (next : Inserts v a b) :
    Inserts v (test v s o a) (test v s o b) := by
  apply LocalCBucket.guardTwin
  rintro go _ rfl
  cases go
  · exact .done
  · exact next

theorem loopInserts (p : Policy) (good : Good r) (env : Start v m s base ptr n) (k : Nat) :
    Inserts v (loop v r s false k) (loop v r s true k) := by
  induction k with
  | zero => exact testInserts s _ .stop
  | succ k ih =>
    apply testInserts
    apply LocalCEvaluation.sequence (inserted (s := s) p _ good.ok good.different env.localKey)
    intro hit
    cases hit
    · have pub := (Bool.and_eq_true_iff.mp (LocalCLookupIO.publicLoad env.localIndex)).1
      exact .access (Bool.and_eq_true_iff.mpr ⟨pub,pub⟩) (fun _ => ih)
    · exact .done

def Execution (v : Visible) (p : Policy) (m u : Memory) (s : Slots) (base n j : Nat)
    (f g : Files) (a b : Code) :=
  ∃ stop t h es, First m s base n j stop ∧ State v m t s stop ∧ matchesFiles f h ∧
    Eval p a u f () t f es ∧ Eval p b u g () t h es

theorem guardStep (o : Order) (env : Start v m s base ptr n) (st : State v m u s j)
    (bound : j ≤ n) (io : matchesFiles f g)
    (next : j < n → Execution v p m u s base n j f g a b) :
    Execution v p m u s base n j f g (test v s o a) (test v s o b) := by
  have read := LocalCBucket.guardReads o.guard
    (st.same.word env.ownerRange env.current) st.slot (st.same.word env.lengthRange env.length)
  by_cases go : j < n
  · obtain ⟨z,t,h,es,first,last,files,raw,ran⟩ := next go
    rw [decide_eq_true go] at read
    exact ⟨z,t,h,_,first,last,files, read _ (fun _ _ => rfl) raw, read _ (fun _ _ => rfl) ran⟩
  · rw [decide_eq_false go] at read
    exact ⟨j,u,g,_,⟨⟨Nat.le_refl j,bound⟩,fun _ _ _ => by omega,fun h => (go h).elim⟩, st, io,
      read _ (fun _ _ => rfl) .done, read _ (fun _ _ => rfl) .done⟩

theorem advanceStep (env : Start v m s base ptr n) (st : State v m u s j) (bound : j < n)
    (miss : ¬ equal m s base j)
    (next : ∀ t, State v m t s (j+1) → Execution v p m t s base n (j+1) f g a b) :
    Execution v p m u s base n j f g (step s a false) (step s b false) := by
  have limit := env.limit
  obtain ⟨out, e, update, _⟩ := LocalCHash.advance st.slot (by omega)
  obtain ⟨z,t,h,es,first,last,files,raw,ran⟩ :=
    next out (afterIndex env st.same st.writable update.same update.written)
  have skipped : ∀ l, j ≤ l → l < z → ¬ equal m s base l := by
    intro l lo hi
    by_cases same : l = j
    · exact same.symm ▸ miss
    · exact first.skipped l (by omega) hi
  rw [← update.memory] at raw ran
  exact ⟨z,t,h,_,⟨⟨Nat.le_trans (Nat.le_succ _) first.bounds.1, first.bounds.2⟩,
    skipped,first.found⟩, last,files,.access update.step raw,.access update.step ran⟩

theorem bodyStep (o : Order) (good : Good r) (env : Start v m s base ptr n)
    (st : State v m u s j) (bound : j < n) (io : matchesFiles f g)
    (next : ∀ t h, State v m t s (j+1) → matchesFiles f h →
      Execution v p m t s base n (j+1) f h a b) :
    Execution v p m u s base n j f g (body v r s o false a) (body v r s o true b) := by
  obtain ⟨input,left,right⟩ := st.input env bound
  obtain ⟨_,_,_,_,_,h,es,files,_,_,raw,ran⟩ := checked p f g io o good.ok good.different
    (st.same.word env.beforeRange env.before) input
  have copied := st.afterCopy env bound
  rw [left,right] at raw ran
  by_cases hit : equal m s base j
  · have yes : (data m (entry base j) == data m s.q) = true := beq_iff_eq.mpr hit
    rw [yes] at raw ran
    exact ⟨j,_,h,_,⟨⟨Nat.le_refl j,Nat.le_of_lt bound⟩,fun _ _ _ => by omega,fun _ => hit⟩,
      copied, files, appendEval (k := step s a) raw .done, appendEval (k := step s b) ran .done⟩
  · have no : (data m (entry base j) == data m s.q) = false := by
      unfold equal at hit
      simp [hit]
    rw [no] at raw ran
    obtain ⟨z,t,out,tail,first,last,io',unseen,seen⟩ :=
      advanceStep env copied bound hit (fun t st' => next t h st' files)
    exact ⟨z,t,out,_,first,last,io',appendEval (k := step s a) raw unseen,
      appendEval (k := step s b) ran seen⟩

theorem loopExecution (good : Good r) (env : Start v m s base ptr n) (st : State v m u s j)
    (io : matchesFiles f g) (bound : j ≤ n) (enough : n ≤ j+k) :
    Execution v p m u s base n j f g (loop v r s false k) (loop v r s true k) := by
  induction k generalizing j u g with
  | zero => exact guardStep _ env st bound io (fun _ => by omega)
  | succ k ih =>
    apply guardStep _ env st bound io
    intro go
    exact bodyStep _ good env st go io fun t h next files =>
      ih next files (by omega) (by omega)

theorem checkedSearch (p : Policy) (io : matchesFiles f g) (good : Good r)
    (env : Start v m s base ptr n) :
    LocalCSearchText.Source ∧ Inserts v (search v r s false) (search v r s true) ∧
    Ready p (search v r s true) m g ∧ Execution v p m m s base n 0 f g
      (search v r s false) (search v r s true) := by
  obtain ⟨u,e,init⟩ := LocalCHash.assign env.localIndex env.indexSpace (x := 0) (by decide)
  have st := afterIndex env (fun _ _ _ => rfl) env.keySpace init.same init.written
  obtain ⟨z,t,h,es,first,last,files,raw,ran⟩ := loopExecution (p := p) good env st io
    (Nat.zero_le n) (k := 8) (by simpa using env.limit)
  have added : Inserts v (search v r s false) (search v r s true) :=
    .access init.allowed (fun _ => loopInserts p good env 8)
  rw [← init.memory] at raw ran
  have done : Eval p (search v r s true) m g () t h
      (.access (LocalCHash.write s.i 0) e :: es) := .access init.step ran
  exact ⟨LocalCSearchText.source, added, LocalCEvaluation.necessary added done,
    z,t,h,_,first,last,files,.access init.step raw,done⟩

run_cmd do
  checkNativeProofAxioms ``testInserts
  checkNativeProofAxioms ``loopInserts
  checkNativeProofAxioms ``guardStep
  checkNativeProofAxioms ``advanceStep
  checkNativeProofAxioms ``bodyStep
  checkNativeProofAxioms ``loopExecution
  checkNativeProofAxioms ``checkedSearch

end NativeProof.LocalCSearch
