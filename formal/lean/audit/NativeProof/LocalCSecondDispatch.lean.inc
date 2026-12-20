import LocalCSecondSetup
import LocalCAppendInsert

/-!
Read both descriptors from the actual reused argument objects. The
generated hash rereads the selected key payload. No lookup result or
precomputed pair supplies the arguments of the generated append.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Memory Visible Byte window value)
open LocalCPrepare (Static Run Command used)
open LocalCReuse (Object)
open LocalCTest (word)
open LocalCEvaluation (Policy Inserts)
open LocalCInput (descriptor)
open LocalCHash (bucket encode)
open LocalCEntry (cell zeroPart)
open LocalCRecord (decode)
open LocalCMove (Readable)
open LocalCTableInit (Zero)
open LocalCDispatch (Next image recover Bytes hashed missed scan scanInserts call ordered
  take takeInserts takeRun argsInserts callInserts)
open LocalCAppend (generated push target targetBound pushInserts requested store)

variable {v : Visible} {p : Policy} {m u : Memory} {i s ptr id dst a b base : Nat}
  {c : Command} {key val bs : List Byte} {k : Next}

def pair (a b : Nat) (key val : List Byte) :=
  descriptor a key.length ++ descriptor b val.length

theorem width (a b : Nat) (key val : List Byte) : (pair a b key val).length = 48 := by
  rw [pair,List.length_append,LocalCInput.width,LocalCInput.width]

theorem copied (obj : Object v m i s ptr id dst bs) :
    image m dst = descriptor (ptr) bs.length := by
  have eq : decode (image m dst) = ⟨ptr,bs.length,bs.length⟩ :=
    (LocalCRecord.fields m dst).trans obj.fields
  have re : encode (decode (image m dst)).ptr ++ encode (decode (image m dst)).len ++
      encode (decode (image m dst)).cap = image m dst :=
    recover _ (by simp [image,window])
  rw [eq] at re
  exact re.symm

theorem payload (s : Static v m) (obj : Object v m 0 base a 6992 24 bs) :
    ∀ j (h : j < bs.length), word v m (a + j) 1 = some bs[j].val := by
  intro j h
  have bound : a + j + 1 ≤ 8208 := by
    have ne : bs ≠ [] := by intro nil; simp [nil] at h
    have range := obj.place.range ne
    omega
  have live : Readable m (a+j) 1 := by
    intro i hi
    rw [Nat.add_assoc]
    exact obj.bytes _ (by omega)
  rw [LocalCAggregate.publicWord (s.pub bound) live]
  have same := obj.value
  rw [LocalCDecision.data,obj.fields] at same
  have item := congrArg (fun ys : List Byte => ys[j]?) same
  simp [window,h] at item
  change some ((value (m (a+j))).val + 256*0) = _
  rw [item,Nat.mul_zero,Nat.add_zero]

theorem dispatched (s : Static v m) (left : Object v m 0 base a 6992 24 key)
    (right : Object v m (used 0 key) (used base key) b 7000 7008 val) (table : Zero m 64 96)
    (added : ∀ a bs, Inserts v (k a bs) (k a bs))
    (next : Run v p (k (cell (bucket key).val) (pair a b key val)) m u) :
    Run v p (call v k (image m 24) (image m 7008)) m u := by
  have fields : decode (image m 24) = ⟨a,key.length,key.length⟩ :=
    (LocalCRecord.fields m 24).trans left.fields
  have read : Bytes v m (a) 0 key := by
    intro j hj
    rw [Nat.zero_add]
    exact payload s left j hj
  have follow : Run v p (scan v k (image m 24) (image m 7008) (bucket key).val) m u := by
    apply missed s table (bucket key).isLt added
    rw [copied left,copied right]
    exact next
  rw [call,fields]
  exact hashed (arg := ⟨a,key.length,key.length⟩)
    (k := scan v k (image m 24) (image m 7008))
    rfl left.limit read (fun _ => scanInserts added) follow

theorem runOrder (p : Policy) (rev : Bool) (s : Static v m)
    (flag : word v m 216 8 = some 1) (left : Object v m 0 base a 6992 24 key)
    (right : Object v m (used 0 key) (used base key) b 7000 7008 val) (table : Zero m 64 96)
    (added : ∀ a bs, Inserts v (k a bs) (k a bs))
    (next : Run v p (k (cell (bucket key).val) (pair a b key val)) m u) :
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
      (s.pub (by decide)) left.header
      (fun l => takeInserts (k := call v k l) (fun _ => callInserts added))
      (takeRun (k := call v k (image m 24)) (s.pub (by decide)) right.header
        (fun _ => callInserts added) ran)
  · exact takeRun (k := fun r => take v 24 (fun l => call v k l r))
      (s.pub (by decide)) right.header
      (fun r => takeInserts (k := fun l => call v k l r) (fun _ => callInserts added))
      (takeRun (k := fun l => call v k l (image m 7008)) (s.pub (by decide)) left.header
        (fun _ => callInserts added) ran)


theorem prepareRequest (p : Policy) (rev : Bool) (call : Call v m base a b c)
    (ins : c.insert = 1)
    (rest : Run v p (LocalCGrant.allocate v (store v (target c.key) (pair a b c.key c.val))) m u) :
    Run v p (generated v rev) m u := by
  obtain ⟨lo,hi⟩ := targetBound c.key
  have empty : Zero m (target c.key) 24 := zeroPart call.table lo hi
  have flag := call.flag
  rw [ins] at flag
  have stat := call.registry.ids.counts.stat
  exact runOrder p rev stat flag call.registry.left call.registry.right call.table (pushInserts v)
    (requested (a := target c.key) stat (by omega) empty rest)

run_cmd do
  checkNativeProofAxioms ``width
  checkNativeProofAxioms ``copied
  checkNativeProofAxioms ``payload
  checkNativeProofAxioms ``dispatched
  checkNativeProofAxioms ``runOrder
  checkNativeProofAxioms ``prepareRequest

end NativeProof.LocalCSecond
