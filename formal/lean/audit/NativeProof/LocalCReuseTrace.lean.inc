import LocalCReuseTraceData

/-!
The complete retained memory trace of second-row input registration.
Each input call reads inside. Only nonempty arguments call
fresh and advance the live index and serial. The value initializer
and insert test occur between the two inputs even on removal.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Eval Files Event)
open LocalCPrepare (Same Target block used)
open LocalCRegrant (Counts freshTrace save getWord saveTail readTail)
open LocalCRowGuard (loadTrace)
open LocalCHash (readEvent)
open LocalCTest (word)

def allocationEvents (i s a : Nat) (xs : List Byte) : List Event :=
  if xs = [] then [] else LocalCRegrant.events i s a xs.length

def inputEvents (m : Memory) (i s a id dst : Nat) (xs : List Byte) : List Event :=
  readEvent m 880 4 :: (allocationEvents i s a xs ++ dataEvents (block i) id dst a (s+1) xs)

def valueEvents (m : Memory) (i s ins b : Nat) (val : List Byte) : List Event :=
  save 7008 (LocalCInput.descriptor 0 0) :: getWord 216 ins ::
    (if ins = 0 then [] else inputEvents m i s b 7000 7008 val)

def pairEvents (m : Memory) (base ins a b : Nat) (key val : List Byte) : List Event :=
  inputEvents m 0 base a 6992 24 key ++ valueEvents m (used 0 key) (used base key) ins b val

def PairTrace (m : Memory) (base ins a b : Nat) (key val : List Byte) (es : List Event) : Prop :=
  es = pairEvents m base ins a b key val

variable {v : Visible} {m t u : Memory} {p : Policy} {f g : Files} {es : List Event}
  {a b i s base ins id dst : Nat} {key val : List Byte}

theorem beforeTrace (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (place : Place a key) (run : Eval p (before v a key) m f () u g es) :
    es = allocationEvents i s a key := by
  unfold before at run
  unfold allocationEvents
  by_cases nil : key = []
  · rw [if_pos nil] at run ⊢
    cases run
    rfl
  rw [if_neg nil] at run ⊢
  obtain ⟨lo,hi⟩ := place.range nil
  exact (freshTrace counts idx limit lo hi run).1

theorem inputTrace (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (outside : word v m 880 4 = some 0) (place : Place a key) (target : Target id dst)
    (run : Eval p (input v i a id dst key) m f () u g es) :
    es = inputEvents m i s a id dst key ∧ g = f := by
  obtain ⟨room,size⟩ := inputRoom outside run
  obtain ⟨_,rfl,rest⟩ := (loadTrace outside).mp run
  simp only [true_and,if_pos size] at rest
  obtain ⟨_,first,h⟩ := prepare p counts idx limit place room size
  obtain ⟨_,begin⟩ := first.exec
  obtain ⟨_,rfl,tail⟩ := afterFirst (begin f) rest
  obtain ⟨rfl,streams⟩ := dataTrace (start h idx limit place size target) tail
  rw [beforeTrace counts idx limit place (begin f)]
  exact ⟨rfl,streams⟩

theorem valueTrace (counts : Counts v t i s) (idx : i < 2) (limit : s < 4)
    (same : Same m t 880 4) (outside : word v m 880 4 = some 0)
    (flag : word v t 216 8 = some ins) (place : Place b val)
    (run : Eval p (value v i b val) t f () u g es) :
    es = valueEvents m i s ins b val ∧ g = f := by
  obtain ⟨w,_,rfl,write,rest⟩ := saveTail run
  have low (a n : Nat) (bound : a+n ≤ 7008) : Same t w a n := write.same (.inl bound)
  have off := same.trans (low _ _ (by decide))
  have test := (low _ _ (by decide)).wordAt flag
  obtain ⟨_,rfl,body⟩ := readTail test rest
  unfold valueEvents
  by_cases no : ins = 0
  · rw [if_pos no] at body ⊢
    cases body
    exact ⟨rfl,rfl⟩
  rw [if_neg no] at body ⊢
  have after : Counts v w i s :=
    ⟨counts.stat.after (LocalCPrepare.mapped write),(low _ _ (by decide)).wordAt counts.live,
      (low _ _ (by decide)).wordAt counts.serial,(low _ _ (by decide)).wordAt counts.tick⟩
  obtain ⟨rfl,rfl⟩ := inputTrace after idx limit (off.wordAt outside) place
    ⟨by decide,by decide⟩ body
  unfold inputEvents readEvent LocalCHash.readEffect
  rw [LocalCHash.Same.image off]
  exact ⟨rfl,rfl⟩

theorem pairTrace (counts : Counts v m 0 base) (bound : base ≤ 2)
    (outside : word v m 880 4 = some 0) (flag : word v m 216 8 = some ins)
    (ka : Place a key) (vb : Place b val)
    (run : Eval p (pair v a b key val) m f () u g es) :
    PairTrace m base ins a b key val es := by
  obtain ⟨_,_,_,keyRun⟩ := firstPart run
  obtain ⟨room,kl⟩ := inputRoom outside keyRun
  obtain ⟨t,pre,first⟩ := inputRun p counts (by decide) (by omega) outside
    ka room kl (id := 6992) (dst := 24) ⟨by decide,by decide⟩
  have test : Same m t 216 8 := fun _ _ => keyFrame first (Or.inl (by unfold Fixed;omega))
  have off : Same m t 880 4 := fun _ _ => keyFrame first (Or.inl (by unfold Fixed;omega))
  obtain ⟨_,begin⟩ := pre.exec
  obtain ⟨_,rfl,last⟩ := afterFirst (begin f) run
  have left := inputTrace counts (by decide) (by omega) outside ka
    ⟨by decide,by decide⟩ (begin f)
  have right := valueTrace first.counts (by unfold used;split <;> decide)
    (by unfold used;split <;> omega) off outside (test.wordAt flag) vb last
  rw [left.1,right.1]
  rfl

run_cmd do
  checkNativeProofAxioms ``beforeTrace
  checkNativeProofAxioms ``inputTrace
  checkNativeProofAxioms ``valueTrace
  checkNativeProofAxioms ``pairTrace

end NativeProof.LocalCReuse
