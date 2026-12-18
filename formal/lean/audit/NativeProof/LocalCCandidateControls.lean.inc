import LocalCCandidate

/-!
Converses for the private lookup reads. In particular, Ready cannot hold
when a byte omitted by the short-circuit comparison would be missing
from the candidate record. A query requires a valid descriptor alone.
The ABI bounds, clocks and assumptions on file opening are external.
-/
namespace NativeProof.LocalCCandidate
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Tree Ready Eval Policy Files chain)
open LocalCTransferLog (Clock)
open LocalCImages (Code Certified observe scalar)
open LocalCMove (Readable)
open LocalCGuardLog (Lookup)
open LocalCLookupIO (seq siteSafe issue)
open LocalStdioForward (Piece)

variable {m u : Memory} {p : Policy} {f g : Files} {live : Bool}
  {addr index fuel i a b n : Nat} {c : Clock} {o : Order} {rev : Bool} {q r : Code}

private theorem start {α β : Type} {q : Tree α} {k : α → Tree β}
    (ok : Ready p (chain k q) m f) : Ready p q m f := by
  induction q generalizing m f with
  | done => trivial
  | stop | send => simp only [chain, Ready] at ok
  | access a l ih =>
    rw [chain,Ready] at ok
    exact fun e got => ih _ (ok _ got)
  | probe a l ih =>
    rw [chain,Ready] at ok
    obtain ⟨e, got, tail⟩ := ok
    exact ⟨_,got,ih _ tail⟩
  | forward _ _ _ _ _ _ ih | log _ _ _ _ _ _ ih =>
    rw [chain,Ready] at ok
    obtain ⟨s,ans,hook,got,tail⟩ := ok
    exact ⟨_,_,_,got,ih _ tail⟩

private theorem finish {α β : Type} {q : Tree α} {k : α → Tree β} {x : α}
    {es : List LocalCEvaluation.Event} (left : Eval p q m f x u g es)
    (ok : Ready p (chain k q) m f) : Ready p (k x) u g := by
  induction left with
  | done => exact ok
  | access got _ ih =>
    rw [chain,Ready] at ok
    exact ih (ok _ got)
  | probe got _ ih =>
    rw [chain,Ready] at ok
    obtain ⟨_,also,tail⟩ := ok
    cases Option.some.inj (got.symm.trans also)
    exact ih tail
  | send => simp only [chain,Ready] at ok
  | forward got _ ih | log got _ ih =>
    rw [chain,Ready] at ok
    obtain ⟨_,_,_,also,tail⟩ := ok
    cases got.symm.trans also
    exact ih tail

private theorem issued {ps : List Piece} (ok : Ready p (seq (issue ps) q) m f) :
    ∃ g, Ready p q m g := by
  rw [seq, issue, LocalCLookupIO.printAt, chain, Ready] at ok
  obtain ⟨out,ans,hook,_,rest⟩ := ok
  cases ans with
  | success => simp [LocalCPrint.positive,chain,Ready] at rest
  | value n =>
    rw [LocalCPrint.positive] at rest
    split at rest
    · exact ⟨_,rest⟩
    · simp only [chain, Ready] at rest

private theorem needed {k : Nat → Code} (ok : Ready p (observe a n k) m f) :
    Readable m a n ∧ Ready p (k (scalar m a n)) m f := by
  have live : Readable m a n := by
    obtain ⟨e,got,_⟩ := ok
    intro i hi
    exact (LocalCFrame.accesses got).2.2.1 _ (by
      simp only [LocalCFrame.inside, LocalCFrame.source]
      omega)
  exact ⟨live, (probeReady live).mp ok⟩

private theorem pairReads {k : Nat → Nat → Code} (ok : Ready p (pair rev a b k) m f) :
    Readable m a 8 ∧ Readable m b 8 := by
  unfold pair at ok
  split at ok
  · exact ⟨(needed (needed ok).2).1,(needed ok).1⟩
  · exact ⟨(needed ok).1,(needed (needed ok).2).1⟩

private theorem displayReads {k : Fields → Code} {perm : LocalCTest.Permutation}
    (ok : Ready p (display perm addr k) m f) : Readable m addr 24 := by
  have all : Readable m addr 8 ∧ Readable m (addr+8) 8 ∧ Readable m (addr+16) 8 := by
    unfold display at ok
    split at ok
    · exact ⟨(needed ok).1,pairReads (needed ok).2⟩
    · obtain ⟨x,z⟩ := pairReads (needed ok).2
      exact ⟨x,(needed ok).1,z⟩
    · obtain ⟨x,y⟩ := pairReads (needed ok).2
      exact ⟨x,y,(needed ok).1⟩
  intro j hj
  by_cases lo : j < 8
  · exact all.1 j lo
  by_cases mid : j < 16
  · rw [show addr+j = addr+8+(j-8) by omega]
    exact all.2.1 _ (by omega)
  · rw [show addr+j = addr+16+(j-16) by omega]
    exact all.2.2 _ (by omega)

private theorem strip {k : Nat → Code} (ok : Ready p (observe a n k) m f) :
    ∃ x, Ready p (k x) m f := ⟨_,(needed ok).2⟩

private theorem passEqual {k : Code} (ok : Ready p (equal rev addr k) m f) :
    Ready p k m f := by
  unfold equal at ok
  split at ok
  · obtain ⟨_,next⟩ := strip ok
    obtain ⟨_,eq⟩ := strip next
    split at eq
    · exact eq
    · exact False.elim eq
  · obtain ⟨_,next⟩ := strip ok
    obtain ⟨_,eq⟩ := strip next
    split at eq
    · exact eq
    · exact False.elim eq

private theorem passAfter {k : Code} (ok : Ready p (afterLength addr k) m f) :
    Ready p k m f := by
  rw [afterLength] at ok
  obtain ⟨_,length⟩ := strip ok
  split at length
  · exact length
  · obtain ⟨_,ptr⟩ := strip length
    split at ptr
    · exact False.elim ptr
    · exact ptr

private theorem passes {k : Code} (ok : Ready p (check rev addr k) m f) : Ready p k m f := by
  rw [check] at ok
  obtain ⟨_,initial⟩ := strip ok
  split at initial
  · exact passAfter (passEqual initial)
  · exact False.elim initial

theorem vectorNeeds (ok : Ready p (vector o addr) m f) :
    Readable m addr 24 ∧ Accept (metadata m addr) := by
  unfold vector at ok
  have live := displayReads (passes ok)
  exact ⟨live,((checkReady live).mp ok).1⟩

private theorem oneByte (live : Readable m a 1) : ∃ b, m a = .byte b :=
  live 0 (by decide)

theorem loopNeeds (header : Readable m addr 24) (ok : Ready p (loop addr fuel i) m f) :
    ∀ j, i ≤ j → j < (metadata m addr).len → ∃ b, m ((metadata m addr).ptr+j) = .byte b := by
  simp only [metadata]
  obtain ⟨ptr,len,_⟩ := words header
  induction fuel generalizing i f with
  | zero =>
    intro j lo hi
    rw [loop, probeReady len] at ok
    have reached : i < scalar m (addr+8) 8 := Nat.lt_of_le_of_lt lo hi
    rw [if_pos reached] at ok
    exact False.elim ok
  | succ fuel ih =>
    intro j lo hi
    have reached : i < scalar m (addr+8) 8 := Nat.lt_of_le_of_lt lo hi
    rw [loop, probeReady len, if_pos reached, probeReady ptr] at ok
    obtain ⟨byte,rest⟩ := needed ok
    by_cases here : j = i
    · subst j
      exact oneByte byte
    · obtain ⟨_,tail⟩ := issued rest
      exact ih tail j (by omega) hi

theorem candidateNeeds (ok : Lookup c live) (safe : Ready p (candidate o c live index addr) m f)
    (nonnull : addr ≠ 0) (aligned : addr % 8 = 0) (bound : addr+24 < 2^64) :
    Header m addr ∧ Readable m (metadata m addr).ptr (metadata m addr).len := by
  have diag := start safe
  unfold diagnostic at diag
  have tail := finish (siteSafe (fun _ => true) p m f ok 75).run diag
  obtain ⟨g,rest⟩ := issued tail
  obtain ⟨all,accepted⟩ := vectorNeeds (start rest)
  have head : Header m addr := ⟨nonnull,aligned,bound,all,accepted⟩
  have body := finish (vectorSafe (fun _ => true) p g o head).run rest
  exact ⟨head,fun j hi => loopNeeds all (start body) j (Nat.zero_le j) hi⟩

theorem candidateCriterion (ok : Lookup c live) (indexBound : index < 2^64)
    (nonnull : addr ≠ 0) (aligned : addr % 8 = 0) (bound : addr+24 < 2^64)
    (range : (metadata m addr).ptr + (metadata m addr).len < 2^64) :
    Ready p (candidate o c live index addr) m f ↔ Header m addr ∧ Payload m addr := by
  constructor
  · intro h
    obtain ⟨head,bytes⟩ := candidateNeeds ok h nonnull aligned bound
    exact ⟨head,range,bytes⟩
  · rintro ⟨head,body⟩
    exact (candidateSafe p f o ok indexBound (v := fun _ => true)
      (fun _ _ => rfl) head body).2.1

theorem queryCriterion {opened success : Bool} (ok : Lookup c true)
    (fresh : c.row = 1 → f 5 = LocalStdioEffects.initial 5)
    (nonnull : addr ≠ 0) (aligned : addr % 8 = 0) (bound : addr+24 < 2^64) :
    Ready p (query o c opened success addr) m f ↔
      opened = false ∧ success = true ∧ Header m addr := by
  constructor
  · intro h
    cases opened with
    | true => simp [query,Ready] at h
    | false =>
      cases success with
      | false => simp [query,LocalCLookupIO.site,seq,chain,Ready] at h
      | true =>
        have tail := finish (siteSafe (fun _ => true) p m f ok 81).run h
        obtain ⟨all,accepted⟩ := vectorNeeds (start tail)
        exact ⟨rfl,rfl,nonnull,aligned,bound,all,accepted⟩
  · rintro ⟨rfl,rfl,head⟩
    exact (querySafe (fun _ => true) p f o ok fresh head).ready

run_cmd do
  checkNativeProofAxioms ``vectorNeeds
  checkNativeProofAxioms ``loopNeeds
  checkNativeProofAxioms ``candidateNeeds
  checkNativeProofAxioms ``candidateCriterion
  checkNativeProofAxioms ``queryCriterion

end NativeProof.LocalCCandidate
