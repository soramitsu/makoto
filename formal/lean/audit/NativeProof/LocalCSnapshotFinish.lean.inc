import LocalCSnapshotState
import LocalCSnapshotCalls

/-!
Join the three clear operations with the exact read and print traces.
A zero field count and descriptor total follow from the two static
initializers and the complete frame through cleanup. No intermediate
stream, counter, event image or drop list is supplied to the caller.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible Byte Effect)
open LocalCEvaluation (Policy Event)
open LocalCPrepare (Same Static count zeroWord)
open LocalCTableInit (Zero)
open LocalCCleanup (Outcome)
open LocalCArena (Allocations walkInserted walkTrace)
open LocalCRecordTail (tailInserts tailTrace)
open LocalCReleaseIds (reportInserts reportTrace)
open LocalCTest (word)

variable {v : Visible} {m z : Memory} {key val : List Byte}

theorem counts (s : Static v z) (initial : Zero m 4384 16) (kept : Same m z 4384 16) :
    word v z 4384 8 = some 0 ∧ word v z 4392 8 = some 0 := by
  have zero : Zero z 4384 16 := fun j hj => (kept j hj).trans (initial j hj)
  refine ⟨zeroWord (s.pub (by decide)) (fun _ _ => zero _ (by omega)),
    zeroWord (s.pub (by decide)) ?_⟩
  intro j hj
  rw [show 4392+j = 4384+(8+j) by omega]
  exact zero _ (by omega)

structure Completed (v : Visible) (p : Policy) (m z : Memory) (key val : List Byte)
    (es : List Event) : Prop where
  state : EndRow v m z key val
  step : Step v p m z (finish v false) (finish v true) (snapshotEvents m ++ es)
  trace : ∃ u t a b c, Resets v m u t z ∧ es = suffix m u t key val a b c
  quiet : bytes 2 es = []
  written : bytes 3 es = payload key val

theorem finished (p : Policy) (s : Static v z) (done : Outcome v z key val)
    (alloc : Allocations z key val) (initial : Zero m 4384 16) (kept : Same m z 4384 16)
    (bk : key.length ≤ 8) (bv : val.length ≤ 8) :
    ∃ final es, Completed v p z final key val es := by
  obtain ⟨empty,desc⟩ := counts s initial kept
  obtain ⟨u,a,drops,first⟩ := clear p s (addr := 6984) (by decide)
  have su := s.after drops.map
  have table : Zero u 64 96 := fun j hj =>
    (drops.keep (b := 64) (n := 96) (by decide) j hj).trans (done.table j hj)
  have book := (LocalCArena.journal done alloc bk bv).keep
    (drops.keep (by decide)) (drops.keep (by decide))
  obtain ⟨t,b,tick,second⟩ := clear p su (addr := 888) (by decide)
  have st := su.after tick.map
  have stable : Same z t 4384 8 := (drops.keep (by decide)).trans (tick.keep (by decide))
  obtain ⟨final,c,fields,third⟩ := clear p st (addr := 4384) (by decide)
  have resets : Resets v z u t final := ⟨drops,tick,fields⟩
  have state := endRow s done alloc desc resets
  have stdout := Step.readOnly (p := p) (snapshotInserted v) (snapshotTrace s done)
  have ids := Step.readOnly (p := p) (reportInserts v) (reportTrace s done bk bv)
  have storage := Step.readOnly (p := p) (tailInserts v) (tailTrace su table)
  have arena := Step.readOnly (p := p) (walkInserted v 4 0) (walkTrace su book)
  have guard := fieldTest p (stable.wordAt empty)
  have all := stdout.thenDo ((ids.thenDo (first.thenDo storage)).thenDo
    ((arena.thenDo second).thenDo (guard.thenDo third)))
  have both := suffixBytes book z t a b c
  exact ⟨final,_,state,all,⟨u,t,a,b,c,resets,rfl⟩,both.1,both.2⟩

run_cmd do
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``finished

end NativeProof.LocalCSnapshot
