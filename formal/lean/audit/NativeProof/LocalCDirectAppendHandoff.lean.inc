import LocalCExit
import LocalCDirectEnterFirst
import LocalCAppendCall

/-!
Recover the inputs to the generated insert directly from the composed
lookup theorem. Determinism identifies the two constructive input proofs
with the very same execution. Removing their common initial operations
leaves the actual lookup run for the frame proof.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Policy Files Eval Event matchesFiles chain)
open LocalCImages (Code)
open LocalCPrepare (Run Initial Answer Valid Command booted paired start clock)
open LocalCEntry (x)
open LocalCLookup (unique)
open LocalCLookupIO (seq)
open LocalCEnter (Order Checked plain observed)
open LocalCGuardLog (Difference)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {m u t : Memory} {v : Visible} {f g h : Files} {p : Policy} {q b : Code}
  {order : List (Fin 4)} {delta : Difference} {es ns : List Event}
  {rows r : Nat} {key val : List Byte}

theorem sameResult (first : Run v p q m u) (other : Run v p q m t) : u = t := by
  obtain ⟨_,a⟩ := first.exec
  obtain ⟨_,b⟩ := other.exec
  exact (unique (a LocalStdioEffects.initial) (b LocalStdioEffects.initial)).2.1

theorem suffix {x : Unit} (first : Eval p q m f x u g es) (whole : Eval p (seq q b) m f () t h ns) :
    ∃ tail, Eval p b u g () t h tail := by
  unfold seq at whole
  induction first generalizing ns with
  | done => exact ⟨ns,whole⟩
  | access got _ ih =>
    rw [chain] at whole
    cases whole with
    | access other rest =>
      cases Option.some.inj (got.symm.trans other)
      exact ih rest
  | probe got _ ih =>
    rw [chain] at whole
    cases whole with
    | probe other rest =>
      cases Option.some.inj (got.symm.trans other)
      exact ih rest
  | send got _ ih =>
    rw [chain] at whole
    cases whole with
    | send other rest =>
      cases Option.some.inj (got.symm.trans other)
      exact ih rest
  | forward got _ ih =>
    rw [chain] at whole
    cases whole with
    | forward other rest =>
      cases got.symm.trans other
      exact ih rest
  | log got _ ih =>
    rw [chain] at whole
    cases whole with
    | log other rest =>
      cases got.symm.trans other
      exact ih rest

structure Counters (v : Visible) (m : Memory) : Prop where
  row : LocalCTest.word v m 6960 8 = some 1
  drops : LocalCTest.word v m 6984 8 = some 0

theorem setupFrame (p : Policy) (s : LocalCPrepare.Static v m)
    (run : Run v p (setup v) m t) : Preserved m t := by
  obtain ⟨b,id,first⟩ := LocalCPrepare.assigned p s (a := 7040) (x := 0) (by decide) (by decide)
  obtain ⟨c,req,second⟩ := LocalCPrepare.assigned p (s.after first.map)
    (a := 7032) (x := 0) (by decide) (by decide)
  obtain ⟨u,set,w⟩ := LocalCPrepare.putRun p ((s.after first.map).after second.map)
    880 [1,0,0,0] (by decide)
  have eq := sameResult run (id.thenDo (req.thenDo set))
  subst t
  intro j hj
  rw [w.frame,second.frame,first.frame]
  all_goals simp only [LocalCFrame.inside,List.length_cons,List.length_nil] <;> omega

theorem Counters.after (before : Counters v m) (same : Preserved m u) : Counters v u := by
  have keep {a : Nat} (lo : 888 ≤ a) (hi : a+8 ≤ 7032) : LocalCPrepare.Same m u a 8 :=
    fun _ _ => same _ (by omega)
  exact ⟨(keep (by decide) (by decide)).wordAt before.row,
    (keep (by decide) (by decide)).wordAt before.drops⟩

theorem handoff (p : Policy) (o : Order) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (spare : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,r,key,val⟩) :
    let begin := start v order ⟨rows,1,r,key,val⟩
    Checked v p m f g (plain v begin o) (observed v begin o (clock key val) delta)
      (fun t => Answer v t key 0 1 1 ∧ Arguments v t key val r ∧ Counters v t) := by
  obtain ⟨s,boot,zero⟩ := booted p init perm good.start good.limit good.flag good.attempt
  obtain ⟨s',also,attempt,kept⟩ := startup p init spare perm good.start good.limit good.attempt
  have eq : s = s' := sameResult boot also
  subst s'
  obtain ⟨u,read,inputs⟩ := paired p zero.rowState good.keyLimit good.valLimit good.skip
  obtain ⟨u',second,args⟩ := arguments p zero kept attempt good.keyLimit good.valLimit
  have eq : u = u' := sameResult read second
  subst u'
  obtain ⟨_,prefixEval⟩ := (boot.thenDo read).exec
  obtain ⟨_,_,_,_,record,_⟩ := LocalCRecord.checked p o.record io inputs.inputs
  obtain ⟨entry,tail,_,info⟩ := inputs.empty zero
  have room : LocalCLookup.Room u x 1 := by
    intro _ _ _
    rw [info]
    decide
  obtain ⟨text,source,add,ready,t,r',w,events,answer,same,raw,ran⟩ :=
    LocalCEnter.first p o io fresh different init perm good
  obtain ⟨_,rest⟩ := suffix (prefixEval f) raw
  obtain ⟨_,lookup⟩ := suffix record rest
  obtain ⟨frame,map⟩ := LocalCExit.preserved entry tail room lookup
  have sameMemory : Preserved u t := fun i h => frame i (by omega)
  have counters : Counters v u := ⟨inputs.row,inputs.inputs.drops⟩
  exact ⟨text,source,add,ready,t,r',w,events,
    ⟨answer,args.after map sameMemory,counters.after sameMemory⟩,same,raw,ran⟩

run_cmd do
  checkNativeProofAxioms ``sameResult
  checkNativeProofAxioms ``suffix
  checkNativeProofAxioms ``setupFrame
  checkNativeProofAxioms ``Counters.after
  checkNativeProofAxioms ``handoff

end NativeProof.LocalCAppend
