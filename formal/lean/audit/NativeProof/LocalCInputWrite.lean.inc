import LocalCHashOwners

/-!
The retained stores and loads used to construct an input object. Runs
counts only memory events. The same steps work for every file state.
The byte map may initially contain uninitialized destination cells.
-/
namespace NativeProof.LocalCInput
open LocalCFrame (Memory Visible Byte Cell Action Effect inside window value evaluate
  install target permit plan)
open LocalCEvaluation (Policy Eval Inserts Event)
open LocalCImages (Code)
open LocalCMove (Public Readable Writable)
open LocalCHash (Same perform load)
open LocalCLookupIO (seq appendEval)
open LocalCTest (word)

def Runs (p : Policy) (prog : Code) (m u : Memory) (count : Nat) :=
  ∃ es, (∀ f, Eval p prog m f () u f es) ∧ es.length = count

structure Write (m u : Memory) (a : Nat) (bs : List Byte) : Prop where
  image : window u ⟨a,bs.length⟩ = bs.map Cell.byte
  frame : ∀ j, ¬ inside ⟨a,bs.length⟩ j → u j = m j

def put (v : Visible) (a : Nat) (bs : List Byte) : Code :=
  perform v (.store a bs) fun _ => .done ()

variable {v : Visible} {m t u : Memory} {a b n k x : Nat} {bs : List Byte} {p : Policy}
  {r s r' s' : Code}

theorem Runs.done (p : Policy) (m : Memory) : Runs p (.done ()) m m 0 :=
  ⟨[], fun _ => .done, rfl⟩

theorem Runs.seq (first : Runs p r m t n) (last : Runs p s t u k) :
    Runs p (seq r s) m u (n+k) := by
  obtain ⟨es, start, rfl⟩ := first
  obtain ⟨ns, finish, rfl⟩ := last
  exact ⟨es ++ ns, fun f => appendEval (k := fun _ => s) (start f) (finish f),
    List.length_append⟩

theorem Runs.load {cont : Nat → Code} (got : word v m a n = some x)
    (rest : Runs p (cont x) m u k) : Runs p (load v a n cont) m u (k+1) := by
  obtain ⟨es, tail, rfl⟩ := rest
  exact ⟨_, fun f => LocalCHash.loadEval got (tail f), rfl⟩

theorem seqInserts (left : Inserts v r r') (right : Inserts v s s') :
    Inserts v (seq r s) (seq r' s') :=
  LocalCEvaluation.sequence (k := fun _ => s) (l := fun _ => s') left (fun _ => right)

theorem putInserts (v : Visible) (a : Nat) (bs : List Byte) :
    Inserts v (put v a bs) (put v a bs) :=
  LocalCHash.performInserts (fun _ => .done)

theorem Write.live (w : Write m u a bs) : Readable u a bs.length := by
  intro i hi
  have member := congrArg (fun xs => xs[i]?) w.image
  exact ⟨bs[i], by simpa [window, hi] using member⟩

theorem Write.bytes (w : Write m u a bs) :
    (window u ⟨a,bs.length⟩).map value = bs := by
  have idByte : value ∘ Cell.byte = id := rfl
  simp [w.image,idByte]

theorem Write.same (w : Write m u a bs) (sep : b+n ≤ a ∨ a+bs.length ≤ b) :
    Same m u b n := by
  intro i hi
  exact w.frame _ (by simp only [inside]; omega)

theorem Write.preserved (w : Write m t a bs) (same : Same t u a bs.length) :
    window u ⟨a,bs.length⟩ = bs.map Cell.byte :=
  same.image.trans w.image

theorem Write.created {act : Action} {e : Effect}
    (whereTo : target act = ⟨a,bs.length⟩) (writes : e.writes = bs.map Cell.byte) :
    Write m (install m act e) a bs := by
  constructor
  · apply List.ext_getElem
    · simp [window]
    · intro i hi _
      simp [window] at hi
      simp [window, install, whereTo, writes, inside, hi]
  · intro j hj
    simp only [install, whereTo, if_neg hj]

theorem store (p : Policy) (pub : Public v a bs.length) (space : Writable m a bs.length) :
    ∃ u, Runs p (put v a bs) m u 1 ∧ Write m u a bs := by
  let e := plan (.store a bs) []
  have yes : permit v .program (.store a bs) = true := by
    exact Bool.and_eq_true_iff.mpr
      ⟨rfl, (Bool.and_eq_true_iff.mp (LocalCLookupIO.publicLoad pub)).1⟩
  have got : evaluate m (.store a bs) = some e := by
    simp [e, evaluate, LocalCFrame.source, target, LocalCFrame.legal,
      LocalCFrame.writable, plan, window]
    exact space
  refine ⟨_, ?_, Write.created (act := .store a bs) (e := e) rfl rfl⟩
  rw [put,perform,if_pos yes]
  exact ⟨[_], fun _ => .access got .done, rfl⟩

run_cmd do
  checkNativeProofAxioms ``Runs.done
  checkNativeProofAxioms ``Runs.seq
  checkNativeProofAxioms ``Runs.load
  checkNativeProofAxioms ``seqInserts
  checkNativeProofAxioms ``putInserts
  checkNativeProofAxioms ``Write.live
  checkNativeProofAxioms ``Write.bytes
  checkNativeProofAxioms ``Write.same
  checkNativeProofAxioms ``Write.preserved
  checkNativeProofAxioms ``Write.created
  checkNativeProofAxioms ``store

end NativeProof.LocalCInput
