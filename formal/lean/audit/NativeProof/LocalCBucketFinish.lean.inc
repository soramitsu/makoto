import LocalCBucketValues

/-!
From the loop exit to lookup_end. Both paths compute and store the
three locals, then read next_cap for CHECK. Their public events retain
every scalar conversion in the selected C evaluation order. Only the
observed path then evaluates the six operands of the private call.
-/
namespace NativeProof.LocalCBucketEnd
open LocalCFrame (Visible Memory Region evaluate install)
open LocalCMove (Public Writable)
open LocalCEvaluation (Tree Policy Files Eval Ready Inserts Event sequence necessary)
open LocalCImages (Code)
open LocalCTest (Read Permutation Twin bytes word scalar_kept loadWord)
open LocalCLookupIO (seq appendEval)
open LocalCGuardLog (Lookup effect)
open LocalCTransferLog (Clock)

variable {α : Type} {v : Visible} {m u : Memory} {p : Policy} {f g : Files}
  {s : Slots} {d : Data} {q : Read α} {x : α} {r : Region}

def reads (m : Memory) : Read α → List Event
  | .done _ | .fail => []
  | .load role addr n k =>
    let e := effect m addr n
    match role with
    | .program => .access (.load addr n) e :: reads m (k e.reads)
    | .probe => reads m (k e.reads)

theorem readEval {k : α → Code} {es : List Event} (value : q.val v m = some x)
    (rest : Eval p (k x) m f () u g es) :
    Eval p (q.emit v k) m f () u g (reads m q ++ es) := by
  induction q with
  | done =>
    simp [Read.val] at value
    subst x
    exact rest
  | fail => contradiction
  | load role addr n next ih =>
    obtain ⟨bs,read,tail⟩ := Option.bind_eq_some_iff.mp value
    have got : word v m addr n = some (LocalCTest.little bs) := by rw [word,read]; rfl
    obtain ⟨_,step,same,_⟩ := LocalCHash.wordLoad got
    unfold bytes at read
    split at read
    · rename_i valid
      have pub := (Bool.and_eq_true_iff.mp valid).1
      cases read
      have cont := ih _ tail
      cases role <;> simp only [Read.emit, pub, ↓reduceIte, reads, List.cons_append]
      · apply Eval.access step
        rw [same]
        exact cont
      · apply Eval.probe step
        rw [same]
        exact cont
    · contradiction

def assign (v : Visible) (q : Read α) (encode : α → Nat) (r : Region) : Code :=
  q.emit v fun x => save r (encode x)

theorem assignInserted (encode : α → Nat) (twin : Twin v q q) (pub : Public v r.base r.size) :
    Inserts v (assign v q encode r) (assign v q encode r) := by
  apply twin
  rintro _ _ rfl
  exact saveInserted pub _

theorem assignEval (p : Policy) (f : Files) (encode : α → Nat) (value : q.val v m = some x)
    (space : Writable m r.base r.size) :
    Eval p (assign v q encode r) m f () (saved m r (encode x)) f
      (reads m q ++ [wrote r (encode x)]) :=
  readEval (k := fun a => save r (encode a)) value (saveEval p f _ space)

structure Order where
  hit : Permutation
  grows : Permutation

def hitTest (o : Order) (s : Slots) := LocalCBucket.guard o.hit (s.loc .atIndex) (s.loc .owner)

def check (v : Visible) (s : Slots) (k : Code) : Code :=
  (loadWord .program (s.loc .nextCap) 8).emit v fun n => if n ≤ 8 then k else .stop

def segment (v : Visible) (o : Order) (s : Slots) (k : Code) : Code :=
  seq (assign v (hitTest o s) flag (region s (.arg .hit)))
    (seq (assign v (growth o.grows s) flag (region s (.arg .grows)))
      (seq (assign v (capacity s) id (region s (.arg .nextCap))) (check v s k)))

def first (m : Memory) (s : Slots) (d : Data) := saved m (region s (.arg .hit)) (flag d.hit)
def second (m : Memory) (s : Slots) (d : Data) :=
  saved (first m s d) (region s (.arg .grows)) (flag d.grows)
def last (m : Memory) (s : Slots) (d : Data) :=
  saved (second m s d) (region s (.arg .nextCap)) d.nextCap

def events (m : Memory) (o : Order) (s : Slots) (d : Data) :=
  (reads m (hitTest o s) ++ [wrote (region s (.arg .hit)) (flag d.hit)]) ++
    ((reads (first m s d) (growth o.grows s) ++ [wrote (region s (.arg .grows)) (flag d.grows)]) ++
      ((reads (second m s d) (capacity s) ++ [wrote (region s (.arg .nextCap)) d.nextCap]) ++
        reads (last m s d) (loadWord .program (s.loc .nextCap) 8)))

private theorem hitDest : dest (.arg .hit) := .inl rfl
private theorem growsDest : dest (.arg .grows) := .inr (.inl rfl)
private theorem nextDest : dest (.arg .nextCap) := .inr (.inr rfl)

theorem segmentInserted {k l : Code} (o : Order) (layout : Layout v s) (tail : Inserts v k l) :
    Inserts v (segment v o s k) (segment v o s l) := by
  apply sequence (assignInserted flag (LocalCBucket.guardTwin o.hit) (layout.visible _ hitDest))
  intro _
  apply sequence (assignInserted flag (growthTwin o.grows) (layout.visible _ growsDest))
  intro _
  apply sequence (assignInserted id capacityTwin (layout.visible _ nextDest))
  intro _
  apply scalar_kept (.load (s.loc .nextCap) 8)
  rintro _ _ rfl
  split
  · exact tail
  · exact .stop

private theorem following {a b : Code} {t : Memory} {es ns : List Event}
    (left : Eval p a m f () t f es) (right : Eval p b t f () u g ns) :
    Eval p (seq a b) m f () u g (es ++ ns) :=
  appendEval (k := fun _ => b) left right

theorem steps (st : State v m s (start s d)) (limit : d.nextCap ≤ 8) :
    State v (first m s d) s (withHit s d) ∧ State v (second m s d) s (withGrows s d) ∧
    State v (last m s d) s (finish s d) := by
  have fits (b : Bool) : flag b < 256^4 := Nat.lt_of_le_of_lt (flagFits b) (by decide)
  have a : State v (first m s d) s (withHit s d) := st.update hitDest (fits _)
  have b : State v (second m s d) s (withGrows s d) := a.update growsDest (fits _)
  have small : d.nextCap < 256^8 := by omega
  exact ⟨a,b,b.update nextDest small⟩

theorem segmentEval (o : Order) (st : State v m s (start s d)) (limit : d.nextCap ≤ 8)
    {k : Code} (tail : Eval p k (last m s d) f () u g []) :
    Eval p (segment v o s k) m f () u g (events m o s d) := by
  obtain ⟨a,b,c⟩ := steps st limit
  apply following (assignEval p f flag (hitValue o.hit st) (st.space _ hitDest))
  apply following (assignEval p f flag (growthValue o.grows a) (a.space _ growsDest))
  apply following (assignEval p f id (capacityValue b) (b.space _ nextDest))
  have got : (loadWord .program (s.loc .nextCap) 8).val v (last m s d) = some d.nextCap := by
    rw [LocalCTest.val_loadWord]
    exact c.get (.arg .nextCap) _ rfl
  rw [← List.append_nil (reads _ _)]
  apply readEval (k := fun n => if n ≤ 8 then k else .stop) got
  rw [if_pos limit]
  exact tail

theorem finished (p : Policy) (f : Files) (o : Order) (st : State v m s (start s d))
    (bound : d.cap ≤ 8) (room : d.grows = true → d.cap ≤ 4)
    {base : Nat} (owners : Owners base) (index : d.slot < 4) (selected : s.ptr = owner base d.slot)
    {c : Clock} {opened : Bool} (ok : Lookup c opened)
    {order : List Arg} {display : List Field} (perm : order.Perm labels) (either : display.Perm fields) :
    let after := last m s d
    let raw := segment v o s (.done ())
    let measured := segment v o s (call c opened true base s.loc order display)
    State v after s (finish s d) ∧ Inserts v raw measured ∧ Ready p measured m f ∧
    Eval p raw m f () after f (events m o s d) ∧
    Eval p measured m f () after (output p after f c s.loc) (events m o s d) := by
  have limit := (accepted bound).mpr room
  have state := (steps st limit).2.2
  have log := safe v p f ok perm either (readyInputs owners index selected state)
  have added := segmentInserted o st.layout log.inserted
  have ran := segmentEval o st limit log.run
  exact ⟨state,added,necessary added ran,segmentEval o st limit .done,ran⟩

def values (s : Slots) (d : Data) : Arg → Nat
  | .slot => d.slot
  | .owner => s.ptr
  | .atIndex => d.pos
  | .hit => flag d.hit
  | .grows => flag d.grows
  | .nextCap => d.nextCap

def metadata (d : Data) : Field → Nat
  | .len => d.len
  | .cap => d.cap

theorem outputValues (p : Policy) (f : Files) (c : Clock) (st : State v m s (finish s d)) :
    output p m f c s.loc =
      LocalCGuardLog.send p (LocalCGuardLog.marked p f c 69) 5 (line (values s d) (metadata d)) := by
  have argsEq : LocalCBucket.image m (args s.loc) = values s d := by
    funext i
    exact (initializedWord (st.get (.arg i) (values s d i) (by cases i <;> rfl))).2
  have fieldsEq : LocalCBucket.image m (offset (values s d .owner)) = metadata d := by
    funext j
    cases j with
    | len => exact (initializedWord (st.get .len d.len rfl)).2
    | cap => exact (initializedWord (st.get .cap d.cap rfl)).2
  simp only [output, argsEq, fieldsEq]

run_cmd do
  checkNativeProofAxioms ``readEval
  checkNativeProofAxioms ``assignInserted
  checkNativeProofAxioms ``assignEval
  checkNativeProofAxioms ``segmentInserted
  checkNativeProofAxioms ``steps
  checkNativeProofAxioms ``segmentEval
  checkNativeProofAxioms ``finished
  checkNativeProofAxioms ``outputValues

end NativeProof.LocalCBucketEnd
