import LocalCDispatchLoop
import LocalCPrepareInitial
import LocalCEntryZero

/-!
The first insert passes two complete arguments by value to mk_fn22.
Their order may vary. The generated code hashes its own key and reads
the selected length in mk_fn27. On the empty path it constructs v15
from the saved arguments, then passes v15 to mk_fn29 and mk_fn28. No
address, hash or pair from the lookup log is supplied to the program.
-/
namespace NativeProof.LocalCDispatch
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (Static Run Object address used zeroWord)
open LocalCTest (word)
open LocalCImages (Code)
open LocalCEvaluation (Policy Inserts)
open LocalCInput (descriptor)
open LocalCHash (bucket load loadInserts)
open LocalCEntry (cell zeroPart)
open LocalCRecord (decode)
open LocalCTableInit (Zero)

abbrev Next := Nat → List Byte → Code

def pair (key val : List Byte) :=
  descriptor (address 0 key) key.length ++ descriptor (address (used 0 key) val) val.length

def scan (v : Visible) (k : Next) (left right : List Byte) (hash : Nat) :=
  load v (cell (hash % 4) + 8) 8 fun len =>
    if 0 < len then .stop else k (cell (hash % 4)) (left ++ right)

def call (v : Visible) (k : Next) (left right : List Byte) :=
  loop v (decode left) (scan v k left right) 8 0 0

def arguments (v : Visible) (rev : Bool) (k : Next) :=
  if rev then take v 7008 fun right => take v 24 fun left => call v k left right
  else take v 24 fun left => take v 7008 fun right => call v k left right

def ordered (v : Visible) (rev : Bool) (k : Next) :=
  load v 216 8 fun insert => if insert = 0 then .stop else arguments v rev k

def program (v : Visible) (k : Next) := ordered v false k

variable {v : Visible} {p : Policy} {m u : Memory} {key val xs ys : List Byte}
  {k : Next} {h : Nat}

theorem width (key val : List Byte) : (pair key val).length = 48 := by
  rw [pair,List.length_append,LocalCInput.width,LocalCInput.width]

theorem scanInserts (added : ∀ a bs, Inserts v (k a bs) (k a bs)) :
    Inserts v (scan v k xs ys h) (scan v k xs ys h) := by
  unfold scan
  apply loadInserts
  intro n
  split
  · exact .stop
  · exact added _ _

theorem callInserts (added : ∀ a bs, Inserts v (k a bs) (k a bs)) :
    Inserts v (call v k xs ys) (call v k xs ys) :=
  loopInserts (k := scan v k xs ys) fun _ => scanInserts added

theorem argsInserts (rev : Bool) (added : ∀ a bs, Inserts v (k a bs) (k a bs)) :
    Inserts v (arguments v rev k) (arguments v rev k) := by
  cases rev
  · exact takeInserts (k := fun l => take v 7008 (call v k l))
      (fun l => takeInserts (k := call v k l) (fun _ => callInserts added))
  · exact takeInserts (k := fun r => take v 24 (fun l => call v k l r))
      (fun r => takeInserts (k := fun l => call v k l r) (fun _ => callInserts added))

theorem inserted (rev : Bool) (added : ∀ a bs, Inserts v (k a bs) (k a bs)) :
    Inserts v (ordered v rev k) (ordered v rev k) := by
  unfold ordered
  apply loadInserts
  intro n
  split
  · exact .stop
  · exact argsInserts rev added

theorem missed (s : Static v m) (table : Zero m 64 96) (small : h < 4)
    (added : ∀ a bs, Inserts v (k a bs) (k a bs))
    (next : Run v p (k (cell h) (xs ++ ys)) m u) :
    Run v p (scan v k xs ys h) m u := by
  have len : word v m (cell h + 8) 8 = some 0 :=
    zeroWord (s.pub (by unfold cell; omega))
      (zeroPart table (by unfold cell; omega) (by unfold cell; omega))
  rw [scan,Nat.mod_eq_of_lt small]
  apply Run.read len
  · intro n
    split
    · exact .stop
    · exact added _ _
  exact next

theorem dispatched (s : Static v m) (left : Object v m 0 24 key)
    (right : Object v m (used 0 key) 7008 val) (table : Zero m 64 96)
    (added : ∀ a bs, Inserts v (k a bs) (k a bs))
    (next : Run v p (k (cell (bucket key).val) (pair key val)) m u) :
    Run v p (call v k (image m 24) (image m 7008)) m u := by
  have fields : decode (image m 24) = ⟨address 0 key,key.length,key.length⟩ :=
    (LocalCRecord.fields m 24).trans left.fields
  have read : Bytes v m (address 0 key) 0 key := by
    intro j hj
    rw [Nat.zero_add]
    exact payload s left j hj
  have follow : Run v p (scan v k (image m 24) (image m 7008) (bucket key).val) m u := by
    apply missed s table (bucket key).isLt added
    rw [copied left,copied right]
    exact next
  rw [call,fields]
  exact hashed (arg := ⟨address 0 key,key.length,key.length⟩)
    (k := scan v k (image m 24) (image m 7008))
    rfl left.limit read (fun _ => scanInserts added) follow

theorem runOrder (p : Policy) (rev : Bool) (s : Static v m)
    (flag : word v m 216 8 = some 1) (left : Object v m 0 24 key)
    (right : Object v m (used 0 key) 7008 val) (table : Zero m 64 96)
    (added : ∀ a bs, Inserts v (k a bs) (k a bs))
    (next : Run v p (k (cell (bucket key).val) (pair key val)) m u) :
    Run v p (ordered v rev k) m u := by
  unfold ordered
  apply Run.read flag
  · intro n
    split
    · exact .stop
    · exact argsInserts rev added
  have ran := dispatched s left right table added next
  cases rev
  · exact takeRun (k := fun l => take v 7008 (call v k l))
      (s.pub (by decide)) left.live
      (fun l => takeInserts (k := call v k l) (fun _ => callInserts added))
      (takeRun (k := call v k (image m 24)) (s.pub (by decide)) right.live
        (fun _ => callInserts added) ran)
  · exact takeRun (k := fun r => take v 24 (fun l => call v k l r))
      (s.pub (by decide)) right.live
      (fun r => takeInserts (k := fun l => call v k l r) (fun _ => callInserts added))
      (takeRun (k := fun l => call v k l (image m 7008)) (s.pub (by decide)) left.live
        (fun _ => callInserts added) ran)

theorem run (p : Policy) (s : Static v m) (flag : word v m 216 8 = some 1)
    (left : Object v m 0 24 key) (right : Object v m (used 0 key) 7008 val)
    (table : Zero m 64 96) (added : ∀ a bs, Inserts v (k a bs) (k a bs))
    (next : Run v p (k (cell (bucket key).val) (pair key val)) m u) :
    Run v p (program v k) m u :=
  runOrder p false s flag left right table added next

run_cmd do
  checkNativeProofAxioms ``width
  checkNativeProofAxioms ``scanInserts
  checkNativeProofAxioms ``callInserts
  checkNativeProofAxioms ``argsInserts
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``missed
  checkNativeProofAxioms ``dispatched
  checkNativeProofAxioms ``runOrder
  checkNativeProofAxioms ``run

end NativeProof.LocalCDispatch
