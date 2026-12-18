import LocalCDirectSearchText
import LocalCDirectDecision
import LocalCScanState
import LocalCCandidateOutput

/-!
One reached candidate, from the caller's input slots through the decision
to break. Both executions consume the same argument reads, struct load,
initialization store and short-circuit events. The log records consume
the separate extra reads and leave the program memory alone.
-/
namespace NativeProof.LocalCSearch
open LocalCFrame (Memory Visible Effect)
open LocalCEvaluation (Policy Files Eval Inserts Tree Event Ready chain)
open LocalCGuardLog (Lookup Difference)
open LocalCTransferLog (Clock)
open LocalCLookupIO (appendEval)
open LocalCAggregate (saved store)
open LocalCCandidate (entry)
open LocalCDecision (Input data)
open LocalCTest
open LocalCSearchText (Source source)

structure Order where
  select : Permutation
  vector : LocalCCandidate.Order
  test : LocalCTest.Order
  guard : Permutation

def after (t : Tree Effect) (dst : Nat) (test : Tree Bool) :=
  chain (fun _ => test) (chain (store dst) t)

def plain (v : Visible) (o : Order) (s : Slots) :=
  after (LocalCCandidate.original v o.select s.before s.i) s.k
    (run v o.test (erase (lookup s.i s.k s.q)))

def logged (v : Visible) (o : Order) (s : Slots) (c : Clock) (live : Bool) (delta : Difference) :=
  after (LocalCCandidate.observed v o.select s.before s.i o.vector c live) s.k
    (LocalCLoggedLookup.expression v o.test c live delta s.i s.k s.q)

def trace (m : Memory) (s : Slots) (o : Order) (addr : Nat) (es : List Event) :=
  (LocalCCandidate.events m o.select s.before s.i addr ++ [LocalCAggregate.event m addr s.k]) ++ es

variable {v : Visible} {m : Memory} {s : Slots} {base index : Nat}
  {c : Clock} {live : Bool} {delta : Difference}

theorem inserted (p : Policy) (o : Order) (ok : Lookup c live)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0) (pub : LocalCMove.Public v s.k 24) :
    Inserts v (plain v o s) (logged v o s c live delta) :=
  LocalCEvaluation.sequence
    (LocalCEvaluation.sequence LocalCCandidate.callerInserts (LocalCAggregate.storeInserts pub))
    (fun _ => LocalCDecision.inserted v p o.test ok different s.i s.k s.q)

theorem checked (p : Policy) (f g : Files) (io : LocalCEvaluation.matchesFiles f g) (o : Order) (ok : Lookup c live)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0) (ptr : word v m s.before 8 = some base)
    (env : Input v m s.i index (entry base index) s.k s.q) :
    let addr := entry base index
    let u := saved m addr s.k
    let hit := data m addr == data m s.q
    let t := lookup s.i s.k s.q
    let name := slotName s.i s.k s.q
    Source ∧ renderTest name (erase t) = some originalSource ∧ renderTest name t = some observedSource ∧
    Inserts v (plain v o s) (logged v o s c live delta) ∧ Ready p (logged v o s c live delta) m g ∧
    ∃ out es, LocalCEvaluation.matchesFiles f out ∧ result v u t = some hit ∧ result v u (erase t) = some hit ∧
      Eval p (plain v o s) m f hit u f (trace m s o addr es) ∧
      Eval p (logged v o s c live delta) m g hit u out (trace m s o addr es) := by
  let addr := entry base index
  let u := saved m addr s.k
  let h := LocalCCandidate.candidateOut p m g c index addr
  have args := fun files => LocalCCandidate.caller p files o.select o.vector ok env.idx ptr
    env.bound env.source env.head env.pay
  have raw := appendEval (k := store s.k) (args f).2.2.1 (LocalCAggregate.storeEval p f addr env.space)
  have observed := appendEval (k := store s.k) (args g).2.2.2
    (LocalCAggregate.storeEval p h addr env.space)
  obtain ⟨out, es, step⟩ := LocalCDecision.execute p h o.test ok different env
  have ran := appendEval (k := fun _ => LocalCLoggedLookup.expression v o.test c live delta
    s.i s.k s.q) observed step
  have ins := inserted (s := s) p o ok different env.dest
  have test := LocalCDecision.inserted v p o.test ok different s.i s.k s.q
  have files : LocalCEvaluation.matchesFiles f h := by
    intro j hj
    exact (io j hj).trans (LocalCCandidate.unchanged (d := j) (by omega) (by omega)).1.symm
  obtain ⟨_, _, first, _, same⟩ := LocalCEvaluation.preserved test (m := u)
    (fun _ _ => rfl) files step
  obtain ⟨rfl,rfl,val⟩ := Read.finish first
  have names := matchesSlots (LocalCDecision.distinct env)
  exact ⟨source, names.2, names.1, ins, LocalCEvaluation.necessary ins ran,
    out, es, same, LocalCDecision.decision env, (val_generate o.test _).symm.trans val,
    appendEval (k := fun _ => run v o.test (erase (lookup s.i s.k s.q))) raw first, ran⟩

run_cmd do
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``checked

end NativeProof.LocalCSearch
