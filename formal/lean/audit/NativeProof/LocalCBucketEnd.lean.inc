import LocalCBucket

/-!
The private lookup_end call. The six argument lvalues can be evaluated
in any order. The slot check precedes address formation. The two owner
field conversions in fprintf occur after lookup_site, in either order.
The final close has an environmental success flag, as in transfer_end.
-/
namespace NativeProof.LocalCBucketEnd
open LocalCFrame (Memory Visible Region)
open LocalCEvaluation (Ready Inserts Policy Files chain)
open LocalCMove (Readable)
open LocalCImages (Code Certified scalar scalarFits)
open LocalCGuardLog (Lookup marked send)
open LocalCTransferLog (Clock)
open LocalCPrint (Allowed)
open LocalStdioForward (Piece)
open LocalCLookupIO (seq seqInserts seqSafe site siteInserts siteSafe issue issueInserts issueSafe)
open LocalCBucket (Values image gather gathered readsInserted)

inductive Arg where
  | slot
  | owner
  | atIndex
  | hit
  | grows
  | nextCap
  deriving DecidableEq

def labels : List Arg := [.slot, .owner, .atIndex, .hit, .grows, .nextCap]

def width : Arg → Nat
  | .hit | .grows => 4
  | _ => 8

def args (loc : Values Arg) (i : Arg) : Region := ⟨loc i, width i⟩

inductive Field where
  | len
  | cap
  deriving DecidableEq

def fields : List Field := [.len,.cap]

def offset (addr : Nat) : Field → Region
  | .len => ⟨addr+8,8⟩
  | .cap => ⟨addr+16,8⟩

-- id,len,cap followed by eight pairs of size_t.
def owner (base i : Nat) := base + i*(24+8*16)

structure Owners (base : Nat) : Prop where
  nonnull : base ≠ 0
  aligned : base % 8 = 0
  bound : base+608 < 2^64

theorem selection {base i : Nat} (valid : Owners base) (index : i < 4) :
    owner base i ≠ 0 ∧ owner base i % 8 = 0 ∧ owner base i + 152 ≤ base+608 ∧
    owner base i + 152 < 2^64 := by
  obtain ⟨pos,aligned,bound⟩ := valid
  unfold owner
  omega

-- In the caller hit and grows are C comparisons or logical results.
def signed (n : Nat) : Int := if n < 2^31 then n else (n : Int) - 2^32

def line (xs : Values Arg) (fs : Values Field) : List Piece :=
  [.text [32], .decimal (xs .slot), .text [32], .decimal (fs .len),
   .text [32], .decimal (fs .cap), .text [32], .decimal (xs .atIndex),
   .text [32], .decimal (signed (xs .hit)), .text [32], .decimal (signed (xs .grows)),
   .text [32], .decimal (xs .nextCap), .text [10]]

def body (c : Clock) (opened : Bool) (base : Nat) (order : List Field) (xs : Values Arg) : Code :=
  if xs .slot < 4 then
    if xs .owner = owner base (xs .slot) then
      seq (site c opened 69) (gather (offset (xs .owner)) order fun fs => issue (line xs fs))
    else .stop
  else .stop

def call (c : Clock) (opened closeOK : Bool) (base : Nat) (loc : Values Arg)
    (order : List Arg) (display : List Field) : Code :=
  seq (gather (args loc) order (body c opened base display)) (if closeOK then .done () else .stop)

def output (p : Policy) (m : Memory) (f : Files) (c : Clock) (loc : Values Arg) : Files :=
  let xs := image m (args loc)
  send p (marked p f c 69) 5 (line xs (image m (offset (xs .owner))))

variable {m : Memory} {v : Visible} {c : Clock} {opened closeOK : Bool} {base : Nat}
  {loc : Values Arg} {order : List Arg} {display : List Field}

theorem bodyInserted (xs : Values Arg) :
    Inserts v (.done ()) (body c opened base display xs) := by
  unfold body
  split
  · split
    · exact seqInserts siteInserts (readsInserted (fun _ => issueInserts) _)
    · exact .stop
  · exact .stop

theorem inserted : Inserts v (.done ()) (call c opened closeOK base loc order display) := by
  apply seqInserts (readsInserted bodyInserted _)
  split
  · exact .done
  · exact .stop

structure Inputs (m : Memory) (base : Nat) (loc : Values Arg) : Prop where
  owners : Owners base
  arguments : ∀ i, Readable m (loc i) (width i)
  index : image m (args loc) .slot < 4
  selected : image m (args loc) .owner = owner base (image m (args loc) .slot)
  hit : image m (args loc) .hit ≤ 1
  grows : image m (args loc) .grows ≤ 1
  metadata : Readable m (owner base (image m (args loc) .slot)+8) 16

theorem address (live : Inputs m base loc) :
    let ptr := image m (args loc) .owner
    ptr ≠ 0 ∧ ptr % 8 = 0 ∧ ptr + 152 ≤ base+608 ∧ ptr + 152 < 2^64 := by
  dsimp only
  rw [live.selected]
  exact selection live.owners live.index

private theorem readable (live : Inputs m base loc) :
    let addr := image m (args loc) .owner
    ∀ i, Readable m (offset addr i).base (offset addr i).size := by
  dsimp only
  rw [live.selected]
  intro i j hj
  cases i with
  | len =>
    change j < 8 at hj
    exact live.metadata j (by omega)
  | cap =>
    change j < 8 at hj
    let addr := owner base (image m (args loc) .slot)
    change ∃ x, m (addr+16+j) = .byte x
    rw [show addr+16+j = addr+8+(8+j) by omega]
    exact live.metadata _ (by omega)

private theorem allowed (live : Inputs m base loc) :
    let xs := image m (args loc)
    ∀ y ∈ line xs (image m (offset (xs .owner))), Allowed y := by
  let xs := image m (args loc)
  have a : xs .slot < 2^64 := scalarFits (loc .slot) 8
  have b : xs .atIndex < 2^64 := scalarFits (loc .atIndex) 8
  have d : xs .nextCap < 2^64 := scalarFits (loc .nextCap) 8
  have e : scalar m (xs .owner+8) 8 < 2^64 := scalarFits _ 8
  have h : scalar m (xs .owner+16) 8 < 2^64 := scalarFits _ 8
  have k : xs .hit ≤ 1 := live.hit
  have l : xs .grows ≤ 1 := live.grows
  have ok (n : Nat) (tiny : n ≤ 1) : signed n = (n : Int) := if_pos (by omega)
  change ∀ y ∈ line xs (image m (offset (xs .owner))), Allowed y
  rw [line, ok _ k, ok _ l]
  simp [Allowed, image, offset]
  omega

theorem safe (v : Visible) (p : Policy) (f : Files) (ok : Lookup c opened)
    (perm : order.Perm labels) (either : display.Perm fields) (live : Inputs m base loc) :
    Certified v p m f (call c opened true base loc order display) (output p m f c loc) := by
  apply seqSafe (g := output p m f c loc)
  · apply gathered (fun i => by cases i <;> decide) perm live.arguments bodyInserted
    rw [body, if_pos live.index, if_pos live.selected]
    apply seqSafe (siteSafe v p m f ok 69)
    apply gathered (fun i => by cases i <;> decide) either (readable live) (fun _ => issueInserts)
    apply issueSafe v p m _ (by simp [line]) (allowed live)
    change 148 < 4096
    decide
  · exact ⟨.done,True.intro,.done⟩

private theorem stopped {p : Policy} {f : Files} {code : Code} (added : Inserts v (.done ()) code) :
    ¬ Ready p (seq code .stop) m f := by
  unfold seq
  induction code generalizing m f with
  | done | stop => simp [chain, Ready]
  | access | send | forward => cases added
  | probe a k ih =>
    cases added with
    | probe _ step =>
      rw [chain, Ready]
      rintro ⟨e,_,run⟩
      exact ih e (step e) run
  | log _ _ _ _ _ _ ih =>
    cases added with
    | log _ step =>
      rw [chain, Ready]
      rintro ⟨_,ans,_,_,run⟩
      exact ih ans (step ans) run

theorem failedClose (p : Policy) (m : Memory) (f : Files) :
    ¬ Ready p (call c opened false base loc order display) m f :=
  stopped (v := fun _ => true) (code := gather (args loc) order (body c opened base display))
    (readsInserted bodyInserted _)

theorem controls (xs : Values Arg) :
    (4 ≤ xs .slot → body c opened base display xs = .stop) ∧
    (xs .owner ≠ owner base (xs .slot) → body c opened base display xs = .stop) ∧
    owner base 3 + 152 = base + 608 ∧
    [Arg.nextCap,.grows,.hit,.atIndex,.owner,.slot].isPerm labels = true ∧
    [Arg.slot,.owner,.atIndex,.hit,.hit,.nextCap].isPerm labels = false ∧
    [Field.cap,.len].isPerm fields = true ∧
    [Field.len].isPerm fields = false := by
  refine ⟨fun h => if_neg (by omega), ?_, by unfold owner; omega, by decide,
    by decide, by decide, by decide⟩
  intro wrong
  simp [body, wrong]

run_cmd do
  checkNativeProofAxioms ``selection
  checkNativeProofAxioms ``bodyInserted
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``address
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``failedClose
  checkNativeProofAxioms ``controls

end NativeProof.LocalCBucketEnd
