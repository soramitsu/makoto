import LocalCHashControl

/-!
The same initial memory supplies the two executions. Only the file
states can differ. Output is specified by the mathematical hash trace
and the address of the first element, independent of scheduling. The
last store is recovered through the byte representation of the slot.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Eval Inserts Policy Files Event Ready necessary)
open LocalCTest (word)
open LocalCGuardLog (Lookup send)
open LocalCTransferLog (Clock)
open LocalLookup (hashLoop hashes hash HashStep)

variable {v : Visible} {m u : Memory} {s : Slots} {data i h : Nat}
  {bs : List Byte} {c : Clock} {live : Bool} {fuel : Nat}

def key (bs : List Byte) : GetAllocation.Bytes := bs.map fun b => (b.val : Int)

def journal (p : Policy) (c : Clock) (data : Nat) : Nat → List HashStep → Files → Files
  | _, [], f => f
  | i, (b,h)::xs, f =>
    journal p c data (i+1) xs (send p (emitted p f c i (data+i) b) 5 (suffix h))

theorem progressed (o : Schedule) (p : Policy) (f g : Files)
    (ok : Lookup c live) (st : State v m s data i h bs) (room : bs.length ≤ fuel) :
    ∃ u es,
      Eval p (loop v c live false s o fuel) m f () u f es ∧
      Eval p (loop v c live true s o fuel) m g () u
        (journal p c data i (hashLoop h (key bs)).2 g) es ∧
      es.length = 2 + 8 * bs.length ∧ Stable s m u ∧
      word v u s.index 8 = some (i + bs.length) ∧
      word v u s.slot 8 = some (hashLoop h (key bs)).1 := by
  induction bs generalizing m i h fuel g with
  | nil =>
    exact ⟨m,_,exitEval p f fuel st,exitEval p g fuel st,guardCount ..,fun _ _ _ => rfl,
      st.index,st.slot⟩
  | cons b bs ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have shorter : bs.length ≤ fuel := by simpa using room
      obtain ⟨t,e,w,d,slot,index,_,same,state⟩ := nextState st
      obtain ⟨u,es,raw,obs,count,stable,ix,last⟩ :=
        ih (record p g c data i h b) state shorter
      refine ⟨u,_,iteration st ok slot index raw,iteration st ok slot index obs,
        ?_,same.trans stable,?_,last⟩
      · rw [List.length_append, bodyCount, count, List.length_cons]
        omega
      · rw [show i + (b::bs).length = i+1 + bs.length by simp; omega]
        exact ix

def bucket (bs : List Byte) := SearchRead.bucket (key bs)

theorem checked (o : Schedule) (p : Policy) (f g : Files)
    (ok : Lookup c live) (env : Input v m s data bs) :
    let raw := execute v c live false s o
    let obs := execute v c live true s o
    Inserts v raw obs ∧ Ready p obs m g ∧
    ∃ u es, Eval p raw m f () u f es ∧
      Eval p obs m g () u (journal p c data 0 (hashes (key bs)) g) es ∧
      es.length = 4 + 8 * bs.length ∧ Stable s m u ∧
      word v u s.index 8 = some bs.length ∧
      word v u s.slot 8 = some (bucket bs).val := by
  obtain ⟨t,e,w,d,slot,index,same,state⟩ := startState env
  obtain ⟨u,es,raw,obs,count,stable,ix,last⟩ := progressed o p f g ok state env.layout.small
  have run : Eval p (execute v c live true s o) m g () u (journal p c data 0 (hashes (key bs)) g)
      (.access (write s.slot 0) e :: .access (write s.index 0) d :: es) :=
    storeEval slot (storeEval index obs)
  refine ⟨executeInserts,necessary executeInserts run,u,_,storeEval slot (storeEval index raw),run,
    ?_,same.trans stable,?_,?_⟩
  · rw [List.length_cons, List.length_cons, count]
    omega
  · rwa [Nat.zero_add] at ix
  · rw [bucket, ← LocalLookup.hashed]
    exact last

theorem examples :
    hashes (key []) = [] ∧
    hashes (key [0]) = [(0,0)] ∧
    hashes (key [255,0,255]) = [(255,3),(0,1),(255,2)] ∧
    (bucket [255,0,255]).val = 2 ∧
    (bucket [255,255,255,255,255,255,255,255]).val = 0 := by decide

run_cmd do
  checkNativeProofAxioms ``progressed
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``examples

end NativeProof.LocalCHash
