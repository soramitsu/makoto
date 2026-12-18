import LocalCBucketArgs
import LocalCLookupIO
import LocalCMoveArgs

/-!
The direct caller reads slot once, then selects one mk_vec_mk_s6 from
the four-element array. The added marker and three field conversions
precede the original 24-byte value read. The value returned to before
comes from the retained aggregate read.
-/
namespace NativeProof.LocalCBucket
open LocalCFrame (Memory Visible Effect covered)
open LocalCEvaluation (Tree Inserts Ready Eval Policy Files chain)
open LocalCMove (Readable Public)
open LocalCImages (Code Certified scalar scalarFits)
open LocalCGuardLog (Lookup effect marked send)
open LocalCTransferLog (Clock)
open LocalCLookupIO (aggregate aggregateSafe site siteInserts siteSafe issue issueInserts issueSafe
  seq seqInserts seqSafe prefixInserts)
open LocalStdioForward (Piece)
open LocalCPrint (Allowed)
open LocalCTest (word loadWord scalar_kept)
open LocalCMoveArgs (Emits)

inductive Member where
  | ptr
  | len
  | cap
  deriving DecidableEq

def members : List Member := [.ptr, .len, .cap]

def header (addr : Nat) : Member → LocalCFrame.Region
  | .ptr => ⟨addr,8⟩
  | .len => ⟨addr+8,8⟩
  | .cap => ⟨addr+16,8⟩

def bucketLine (addr : Nat) (vals : Values Member) : List Piece :=
  [.text [32], .decimal addr, .text [32], .decimal (vals .ptr), .text [32],
   .decimal (vals .len), .text [32], .decimal (vals .cap), .text [10]]

def diagnostic (c : Clock) (opened : Bool) (order : List Member) (addr : Nat) : Code :=
  seq (site c opened 66) (gather (header addr) order fun vals => issue (bucketLine addr vals))

def output (p : Policy) (m : Memory) (f : Files) (c : Clock) (addr : Nat) : Files :=
  send p (marked p f c 66) 5 (bucketLine addr (image m (header addr)))

def bucket (c : Clock) (opened : Bool) (order : List Member) (addr : Nat) : Tree Effect :=
  chain (fun _ => aggregate addr) (diagnostic c opened order addr)

variable {v : Visible} {m : Memory} {c : Clock} {opened : Bool} {order : List Member}
  {addr : Nat}

theorem diagnosticInserted : Inserts v (.done ()) (diagnostic c opened order addr) :=
  seqInserts siteInserts (readsInserted (fun _ => issueInserts) _)

theorem safe (v : Visible) (p : Policy) (f : Files) (ok : Lookup c opened)
    (perm : order.Perm members) (bound : addr+24 < 2^64) (live : Readable m addr 24) :
    Certified v p m f (diagnostic c opened order addr) (output p m f c addr) := by
  have fields : ∀ i, Readable m (header addr i).base (header addr i).size := by
    intro i
    cases i with
    | ptr => exact fun j hj => live j (Nat.lt_trans hj (by simp [header]))
    | len => exact subregion (shift := 8) live (by simp [header])
    | cap => exact subregion (shift := 16) live (by simp [header])
  have fits (a : Nat) : scalar m a 8 < 2^64 := scalarFits a 8
  apply seqSafe (siteSafe v p m f ok 66)
  apply gathered (fun i => by cases i <;> decide) perm fields (fun _ => issueInserts)
  apply issueSafe v p m _ (by simp [bucketLine])
  · have ptr := fits addr
    have len := fits (addr+8)
    have cap := fits (addr+16)
    simp [bucketLine, image, header, Allowed]
    omega
  · change 85 < 4096
    decide

theorem returned (p : Policy) (f : Files) (ok : Lookup c opened)
    (perm : order.Perm members) (bound : addr+24 < 2^64)
    (pub : Public v addr 24) (live : Readable m addr 24) :
    let e := effect m addr 24
    Inserts v (aggregate addr) (bucket c opened order addr) ∧
    Ready p (bucket c opened order addr) m f ∧
    Eval p (aggregate addr) m f e m f [.access (.load addr 24) e] ∧
    Eval p (bucket c opened order addr) m f e m (output p m f c addr) [.access (.load addr 24) e] :=
  aggregateSafe p f pub live (safe v p f ok perm bound live)

structure Table (base : Nat) : Prop where
  nonnull : base ≠ 0
  aligned : base % 8 = 0
  limit : base+96 < 2^64

def entry (base i : Nat) := base + i*24

variable {base i slot : Nat}

theorem selection (table : Table base) (index : i < 4) :
    entry base i ≠ 0 ∧ entry base i % 8 = 0 ∧ entry base i + 24 ≤ base+96 ∧
    entry base i + 24 < 2^64 := by
  obtain ⟨lo,align,hi⟩ := table
  unfold entry
  omega

-- The full slot read is part of both executions. Instrumentation itself
-- does not inspect slots in other buckets. Invalid indices or access
-- outside the program region give no successful caller evaluation.
def select (v : Visible) (base : Nat) (k : Nat → Tree Effect) (i : Nat) : Tree Effect :=
  if i < 4 ∧ covered v ⟨entry base i,24⟩ true then k (entry base i) else .stop

def original (v : Visible) (base slot : Nat) :=
  (loadWord .program slot 8).emit v (select v base aggregate)

def observed (v : Visible) (base slot : Nat) (c : Clock) (opened : Bool) (order : List Member) :=
  (loadWord .program slot 8).emit v (select v base (bucket c opened order))

theorem inserted : Inserts v (original v base slot) (observed v base slot c opened order) := by
  apply scalar_kept (.load slot 8)
  rintro i _ rfl
  unfold select
  split
  · rename_i good
    exact prefixInserts diagnosticInserted (.access (Bool.and_eq_true_iff.mpr ⟨good.2,rfl⟩) fun _ => .done)
  · exact .stop

theorem caller (p : Policy) (f : Files) (ok : Lookup c opened)
    (perm : order.Perm members) (table : Table base) (index : i < 4)
    (readIndex : word v m slot 8 = some i) (pub : Public v (entry base i) 24)
    (live : Readable m (entry base i) 24) :
    let addr := entry base i
    let e := effect m addr 24
    let events := [LocalCEvaluation.Event.access (.load slot 8) (effect m slot 8),
      .access (.load addr 24) e]
    let raw := original v base slot
    let measured := observed v base slot c opened order
    Inserts v raw measured ∧ Ready p measured m f ∧ Eval p raw m f e m f events ∧
      Eval p measured m f e m (output p m f c addr) events := by
  have visible : covered v ⟨entry base i,24⟩ true = true := by
    simp [covered, List.all_eq_true, List.mem_range]
    exact pub
  have kept (k : Nat → Tree Effect) : select v base k i = k (entry base i) :=
    if_pos ⟨index,visible⟩
  obtain ⟨_,_,plain,measured⟩ := returned p f ok perm (selection table index).2.2.2 pub live
  rw [← kept aggregate] at plain
  rw [← kept (bucket c opened order)] at measured
  have run := Emits.wordLoad readIndex (select v base (bucket c opened order)) (fun _ _ => rfl) measured
  exact ⟨inserted, LocalCEvaluation.necessary inserted run,
    Emits.wordLoad readIndex (select v base aggregate) (fun _ _ => rfl) plain, run⟩

theorem controls :
    select v base aggregate 4 = .stop ∧
    select (fun _ => false) base aggregate 0 = .stop ∧
    entry base 3 + 24 = base + 96 ∧
    [Member.cap,.ptr,.len].isPerm members = true ∧
    [Member.ptr,.cap,.cap].isPerm members = false ∧
    [Member.len,.ptr].isPerm members = false := by
  exact ⟨rfl,rfl,by unfold entry; omega,by decide,by decide,by decide⟩

run_cmd do
  checkNativeProofAxioms ``diagnosticInserted
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``returned
  checkNativeProofAxioms ``selection
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``caller
  checkNativeProofAxioms ``controls

end NativeProof.LocalCBucket
