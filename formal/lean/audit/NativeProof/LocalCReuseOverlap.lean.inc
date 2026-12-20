import LocalCReusePair
import LocalCRegrantSteps
import LocalCRowGuard

/-!
Disjointness is also necessary. Recover the actual input call from a
completed value initializer, including the preceding zero descriptor
store. Replay the independently constructed key prefix to identify
the memory at value entry. No disjointness hypothesis is used in this
direction. Empty vectors occupy no bytes.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Eval Files Event chain)
open LocalCPrepare (Same)
open LocalCRegrant (Counts overlap saveTail readTail)
open LocalCRowGuard (loadTrace)
open LocalCImages (Code)
open LocalCTest (word)
open LocalCLookupIO (seq)

variable {v : Visible} {m t u : Memory} {p : Policy} {f g h : Files} {es ns : List Event}
  {a b i base ins : Nat} {key val : List Byte} {q r : Code}

theorem firstPart (run : Eval p (seq q r) m f () u g es) :
    ∃ t h pre, Eval p q m f () t h pre := by
  unfold seq at run
  induction q generalizing m f es with
  | done x => cases x; exact ⟨_,_,_,.done⟩
  | stop => rw [chain] at run; cases run
  | access _ _ ih =>
    rw [chain] at run
    cases run with
    | access got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.access got first⟩
  | probe _ _ ih =>
    rw [chain] at run
    cases run with
    | probe got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.probe got first⟩
  | send _ _ _ _ ih =>
    rw [chain] at run
    cases run with
    | send got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.send got first⟩
  | forward _ _ _ _ _ _ ih =>
    rw [chain] at run
    cases run with
    | forward got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.forward got first⟩
  | log _ _ _ _ _ _ ih =>
    rw [chain] at run
    cases run with
    | log got next =>
      obtain ⟨_,_,_,first⟩ := ih _ next
      exact ⟨_,_,_,.log got first⟩

theorem afterFirst {x : Unit} (first : Eval p q m f x t h es)
    (run : Eval p (seq q r) m f () u g ns) :
    ∃ tail, ns = es ++ tail ∧ Eval p r t h () u g tail := by
  unfold seq at run
  induction first generalizing ns with
  | done => exact ⟨ns,rfl,run⟩
  | access got _ ih =>
    rw [chain] at run
    cases run with
    | access other rest =>
      cases Option.some.inj (got.symm.trans other)
      obtain ⟨tail,rfl,last⟩ := ih rest
      exact ⟨tail,rfl,last⟩
  | probe got _ ih =>
    rw [chain] at run
    cases run with
    | probe other rest =>
      cases Option.some.inj (got.symm.trans other)
      exact ih rest
  | send got _ ih =>
    rw [chain] at run
    cases run with
    | send other rest =>
      cases Option.some.inj (got.symm.trans other)
      obtain ⟨tail,rfl,last⟩ := ih rest
      exact ⟨tail,rfl,last⟩
  | forward got _ ih =>
    rw [chain] at run
    cases run with
    | forward other rest =>
      cases got.symm.trans other
      obtain ⟨tail,rfl,last⟩ := ih rest
      exact ⟨tail,rfl,last⟩
  | log got _ ih =>
    rw [chain] at run
    cases run with
    | log other rest =>
      cases got.symm.trans other
      exact ih rest

theorem inputRoom {id dst : Nat} (outside : word v m 880 4 = some 0)
    (run : Eval p (input v i b id dst val) m f () u g es) : Room m b val ∧ val.length ≤ 8 := by
  obtain ⟨_,_,rest⟩ := (loadTrace outside).mp run
  simp only [true_and] at rest
  split at rest
  · refine ⟨?_,by assumption⟩
    intro j hj
    have ne : val ≠ [] := by intro nil; simp [nil] at hj
    rw [before,if_neg ne] at rest
    obtain ⟨_,_,_,allocation⟩ := firstPart rest
    exact Decidable.byContradiction fun occupied => overlap hj occupied allocation
  · cases rest

theorem valueRoom (outside : word v m 880 4 = some 0)
    (flag : word v m 216 8 = some ins) (skip : ins = 0 → val = [])
    (run : Eval p (value v i b val) m f () u g es) : Room m b val := by
  obtain ⟨w,_,_,write,rest⟩ := saveTail run
  have test := (write.same (b := 216) (n := 8) (.inl (by decide))).wordAt v
  have off := (write.same (b := 880) (n := 4) (.inl (by decide))).wordAt v
  obtain ⟨_,_,body⟩ := readTail (test.trans flag) rest
  intro j hj
  have yes : ins ≠ 0 := by intro nil; simp [skip nil] at hj
  simp only [if_neg yes] at body
  have free := (inputRoom (off.trans outside) body).1 j hj
  exact Decidable.byContradiction fun live => LocalCPrepare.mapped write _ live free

theorem valuePlan (left : Object v m 0 base a 6992 24 key) (place : Place b val)
    (outside : word v m 880 4 = some 0) (flag : word v m 216 8 = some ins)
    (skip : ins = 0 → val = []) (run : Eval p (value v i b val) m f () u g es) :
    Plan a b key val := by
  refine ⟨left.place,place,?_⟩
  by_cases empty : key = []
  · exact Or.inl (by simp [left.place.null empty,empty])
  by_cases nil : val = []
  · exact Or.inr (by simp [place.null nil,nil])
  have pos := List.length_pos_iff.mpr empty
  have len := List.length_pos_iff.mpr nil
  have free := valueRoom outside flag skip run
  apply Decidable.byContradiction
  intro clash
  have offset : max a b-a < key.length := by omega
  obtain ⟨x,current⟩ := left.bytes _ offset
  have blocked := free (max a b-b) (by omega)
  rw [Nat.add_sub_of_le (show a ≤ max a b by omega)] at current
  rw [Nat.add_sub_of_le (show b ≤ max a b by omega),current] at blocked
  cases blocked

theorem pairPlan (counts : Counts v m 0 base) (bound : base ≤ 2)
    (outside : word v m 880 4 = some 0) (flag : word v m 216 8 = some ins)
    (ka : Place a key) (vb : Place b val)
    (skip : ins = 0 → val = []) (run : Eval p (pair v a b key val) m f () u g es) :
    Plan a b key val := by
  obtain ⟨_,_,_,keyRun⟩ := firstPart run
  obtain ⟨room,kl⟩ := inputRoom outside keyRun
  obtain ⟨t,start,first⟩ := inputRun p counts (by decide) (by omega) outside
    ka room kl (id := 6992) (dst := 24) ⟨by decide,by decide⟩
  have test : Same m t 216 8 := fun _ _ => keyFrame first (Or.inl (by unfold Fixed;omega))
  have off : Same m t 880 4 := fun _ _ => keyFrame first (Or.inl (by unfold Fixed;omega))
  obtain ⟨_,begin⟩ := start.exec
  obtain ⟨_,_,last⟩ := afterFirst (begin f) run
  exact valuePlan first.obj vb (off.wordAt outside) (test.wordAt flag) skip last

theorem pairIff (p : Policy) (f : Files) (counts : Counts v m 0 base) (bound : base ≤ 2)
    (outside : word v m 880 4 = some 0) (flag : word v m 216 8 = some ins)
    (zero : word v m 7000 8 = some 0) (free : ∀ j, 8192 ≤ j → j < 8208 → m j = .freed)
    (ka : Place a key) (vb : Place b val) (kl : key.length ≤ 8) (vl : val.length ≤ 8)
    (skip : ins = 0 → val = []) :
    (∃ u g es, Eval p (pair v a b key val) m f () u g es) ↔
      (a+key.length ≤ b ∨ b+val.length ≤ a) := by
  constructor
  · rintro ⟨_,_,_,run⟩
    exact (pairPlan counts bound outside flag ka vb skip run).apart
  · intro apart
    obtain ⟨u,run,_⟩ := paired p counts bound outside flag zero free ⟨ka,vb,apart⟩ kl vl skip
    obtain ⟨es,exec⟩ := run.exec
    exact ⟨u,f,es,exec f⟩

run_cmd do
  checkNativeProofAxioms ``firstPart
  checkNativeProofAxioms ``afterFirst
  checkNativeProofAxioms ``inputRoom
  checkNativeProofAxioms ``valueRoom
  checkNativeProofAxioms ``valuePlan
  checkNativeProofAxioms ``pairPlan
  checkNativeProofAxioms ``pairIff

end NativeProof.LocalCReuse
