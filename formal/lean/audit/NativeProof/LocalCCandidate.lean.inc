import LocalCCandidateFields
import LocalCLookupIO

/-!
The begin and candidate helpers in the lookup trace. Output is calculated
from the cells loaded at each step. In particular a candidate is printed
in full even when a later length test will fail. The final access is the
original aggregate load and does not reuse the diagnostic field reads.
-/
namespace NativeProof.LocalCCandidate
open LocalCFrame (Memory Visible Effect)
open LocalCEvaluation (Tree Ready Eval Inserts Policy Files chain)
open LocalCTransferLog (Clock)
open LocalCImages (Code Certified observe observeInserts observeSafe scalar scalarFits)
open LocalCMove (Readable Public)
open LocalCGuardLog (Lookup send marked effect)
open LocalCLookupIO (seq seqSafe seqInserts issue issueSafe issueInserts lf lfSafe lfInserts
  site siteSafe siteInserts next aggregate aggregateSafe)
open LocalStdioForward (Piece)
open LocalCPrint (Allowed limit)

variable {m : Memory} {v : Visible} {p : Policy} {f g : Files} {live : Bool}
  {addr index fuel i : Nat} {c : Clock} {o : Order}

def fields (addr : Nat) (w : Fields) : List Piece :=
  [.text [32], .decimal addr, .text [32], .decimal w.ptr,
   .text [32], .decimal w.len, .text [32], .decimal w.cap]

def single (x : Nat) : List Piece := [.text [32], .decimal x]

def vector (o : Order) (addr : Nat) : Code :=
  check o.capFirst addr (display o.display addr fun w => issue (fields addr w))

def vectorOut (p : Policy) (m : Memory) (f : Files) (addr : Nat) :=
  send p f 5 (fields addr (metadata m addr))

theorem vectorInserts : Inserts v (.done ()) (vector o addr) :=
  checkInserts (displayInserts (fun _ => issueInserts))

theorem vectorSafe (v : Visible) (p : Policy) (f : Files) (o : Order)
    (head : Header m addr) :
    Certified v p m f (vector o addr) (vectorOut p m f addr) := by
  apply checkSafe head
  apply displaySafe head (fun _ => issueInserts)
  apply issueSafe
  · simp [fields]
  · have fits (a : Nat) : scalar m a 8 < 2^64 := scalarFits a 8
    have ptr := fits addr
    have len := fits (addr+8)
    have cap := fits (addr+16)
    have bound := head.bound
    simp [fields, metadata, Allowed]
    omega
  · change 84 < 4096
    decide

private theorem singleSafe (v : Visible) (p : Policy) (m : Memory) (f : Files)
    {x : Nat} (small : x < 2^64) :
    Certified v p m f (issue (single x)) (send p f 5 (single x)) := by
  apply issueSafe
  · simp [single]
  · simp [single, Allowed]; omega
  · change 21 < 4096
    decide

-- File contents here are logical contents. The successful fopen in row
-- one can leave that state unchanged only on an initially empty file.
def query (o : Order) (c : Clock) (opened success : Bool) (addr : Nat) : Code :=
  if opened then .stop else seq (site c success 81) (seq (vector o addr) lf)

def queryOut (p : Policy) (m : Memory) (f : Files) (c : Clock) (addr : Nat) :=
  let start := if c.row = 1 then LocalCEvaluation.put f 5 (LocalStdioEffects.initial 5) else f
  next p (vectorOut p m (marked p start c 81) addr)

theorem queryInserts {opened success : Bool} :
    Inserts v (.done ()) (query o c opened success addr) := by
  unfold query
  split
  · exact .stop
  · exact seqInserts siteInserts (seqInserts vectorInserts lfInserts)

theorem querySafe (v : Visible) (p : Policy) (f : Files) (o : Order)
    (ok : Lookup c true) (fresh : c.row = 1 → f 5 = LocalStdioEffects.initial 5)
    (head : Header m addr) :
    Certified v p m f (query o c false true addr) (queryOut p m f c addr) := by
  have start : (if c.row = 1 then LocalCEvaluation.put f 5 (LocalStdioEffects.initial 5) else f) = f := by
    split
    · rename_i first
      rw [← fresh first]
      funext j
      unfold LocalCEvaluation.put
      split
      · subst j; rfl
      · rfl
    · rfl
  unfold queryOut
  rw [start]
  exact seqSafe (siteSafe v p m f ok 81) (seqSafe (vectorSafe v p _ o head) (lfSafe v p m _))

-- Even the last test of the for loop reads v->len. Fuel exhaustion
-- with a true guard fails. The earlier metadata check gives enough fuel.
def loop (addr : Nat) : Nat → Nat → Code
  | 0, i => observe (addr+8) 8 fun n => if i < n then .stop else .done ()
  | fuel+1, i =>
    observe (addr+8) 8 fun n =>
    if i < n then
      observe addr 8 fun ptr =>
      observe (ptr+i) 1 fun byte =>
      seq (issue (single byte)) (loop addr fuel (i+1))
    else .done ()

def emitN (p : Policy) (m : Memory) (ptr : Nat) : Nat → Nat → Files → Files
  | 0, _, f => f
  | n+1, i, f => emitN p m ptr n (i+1) (send p f 5 (single (scalar m (ptr+i) 1)))

theorem loopInserts : Inserts v (.done ()) (loop addr fuel i) := by
  induction fuel generalizing i with
  | zero =>
    apply observeInserts
    intro _
    split
    · exact .stop
    · exact .done
  | succ fuel ih =>
    apply observeInserts
    intro _
    split
    · exact observeInserts fun _ => observeInserts fun _ => seqInserts issueInserts ih
    · exact .done

theorem loopSafe (v : Visible) (p : Policy) (f : Files) (head : Header m addr)
    (bytes : Payload m addr) (room : (metadata m addr).len ≤ i+fuel) :
    Certified v p m f (loop addr fuel i)
      (emitN p m (metadata m addr).ptr ((metadata m addr).len-i) i f) := by
  obtain ⟨ptr,len,_⟩ := words head.live
  induction fuel generalizing i f with
  | zero =>
    rw [Nat.add_zero] at room
    rw [loop, Nat.sub_eq_zero_of_le room, emitN]
    apply observeSafe len
    · intro _
      split
      · exact .stop
      · exact .done
    change scalar m (addr+8) 8 ≤ i at room
    rw [if_neg (Nat.not_lt.mpr room)]
    exact ⟨.done,trivial,.done⟩
  | succ fuel ih =>
    rw [loop]
    apply observeSafe len
    · intro _
      split
      · exact observeInserts fun _ => observeInserts fun _ => seqInserts issueInserts loopInserts
      · exact .done
    split
    · rename_i reached
      change i < (metadata m addr).len at reached
      have read : Readable m ((metadata m addr).ptr+i) 1 := by
        intro j hj
        rw [Nat.add_assoc]
        exact bytes.live (i+j) (by omega)
      apply observeSafe ptr
      · exact fun _ => observeInserts fun _ => seqInserts issueInserts loopInserts
      apply observeSafe read
      · exact fun _ => seqInserts issueInserts loopInserts
      rw [show (metadata m addr).len-i = (metadata m addr).len-(i+1)+1 by omega, emitN]
      have fit : scalar m ((metadata m addr).ptr+i) 1 < 256 := scalarFits _ 1
      exact seqSafe (singleSafe v p m f (Nat.lt_trans fit (by decide))) (ih _ (by omega))
    · rename_i finished
      change ¬ i < (metadata m addr).len at finished
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt finished), emitN]
      exact ⟨.done,trivial,.done⟩

def diagnostic (o : Order) (c : Clock) (live : Bool) (index addr : Nat) :=
  seq (site c live 75)
    (seq (issue (single index)) (seq (vector o addr) (seq (loop addr 8 0) lf)))

def candidateOut (p : Policy) (m : Memory) (f : Files) (c : Clock) (index addr : Nat) :=
  let start := send p (marked p f c 75) 5 (single index)
  let w := metadata m addr
  next p (emitN p m w.ptr w.len 0 (vectorOut p m start addr))

theorem diagnosticInserts : Inserts v (.done ()) (diagnostic o c live index addr) :=
  seqInserts siteInserts
    (seqInserts issueInserts (seqInserts vectorInserts (seqInserts loopInserts lfInserts)))

theorem diagnosticSafe (v : Visible) (p : Policy) (f : Files) (o : Order)
    (ok : Lookup c live) (indexBound : index < 2^64) (head : Header m addr)
    (bytes : Payload m addr) :
    Certified v p m f (diagnostic o c live index addr) (candidateOut p m f c index addr) :=
  by
    unfold diagnostic
    apply seqSafe (siteSafe v p m f ok 75)
    apply seqSafe (singleSafe v p m _ indexBound)
    apply seqSafe (vectorSafe v p _ o head)
    have body := loopSafe (i := 0) (fuel := 8) v p
      (vectorOut p m (send p (marked p f c 75) 5 (single index)) addr) head bytes head.checked.1
    rw [Nat.sub_zero] at body
    apply seqSafe body
    exact lfSafe v p m _

def candidate (o : Order) (c : Clock) (live : Bool) (index addr : Nat) : Tree Effect :=
  chain (fun _ => aggregate addr) (diagnostic o c live index addr)

theorem candidateSafe (p : Policy) (f : Files) (o : Order)
    (ok : Lookup c live) (indexBound : index < 2^64) (pub : Public v addr 24)
    (head : Header m addr) (bytes : Payload m addr) :
    let e := effect m addr 24
    let result := candidate o c live index addr
    Inserts v (aggregate addr) result ∧ Ready p result m f ∧
    Eval p (aggregate addr) m f e m f [.access (.load addr 24) e] ∧
    Eval p result m f e m (candidateOut p m f c index addr) [.access (.load addr 24) e] :=
  aggregateSafe p f pub head.live (diagnosticSafe v p f o ok indexBound head bytes)

run_cmd do
  checkNativeProofAxioms ``vectorInserts
  checkNativeProofAxioms ``vectorSafe
  checkNativeProofAxioms ``queryInserts
  checkNativeProofAxioms ``querySafe
  checkNativeProofAxioms ``loopInserts
  checkNativeProofAxioms ``loopSafe
  checkNativeProofAxioms ``diagnosticInserts
  checkNativeProofAxioms ``diagnosticSafe
  checkNativeProofAxioms ``candidateSafe

end NativeProof.LocalCCandidate
