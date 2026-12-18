import LocalCHashOrder

/-!
The test reads both operands even on the final failed comparison. The
readback for lookup_hash is between the slot store and the prefix
increment. Each iteration can have its own expression order.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible Byte Action Effect)
open LocalCEvaluation (Eval Inserts Policy Files Event Ready necessary)
open LocalCTest (word)
open LocalCImages (Code observe)
open LocalCGuardLog (Lookup send)
open LocalCTransferLog (Clock)
open LocalCLookupIO (issue issueInserts prefixEval prefixInserts)
open LocalCInterleave (legal)

variable {v : Visible} {p : Policy} {m u t : Memory} {f g : Files}
  {es : List Event} {s : Slots} {data i h : Nat} {b : Byte} {bs : List Byte}
  {c : Clock} {live mode : Bool} {raw obs : Code}

def test (v : Visible) (s : Slots) (rev : Bool) (k : Bool → Code) :=
  if rev then
    load v (s.key+8) 8 fun n => load v s.index 8 fun j => k (decide (j < n))
  else
    load v s.index 8 fun j => load v (s.key+8) 8 fun n => k (decide (j < n))

def guardEvents (s : Slots) (m : Memory) (rev : Bool) :=
  let len := readEvent m (s.key+8) 8
  let ix := readEvent m s.index 8
  if rev then [len,ix] else [ix,len]

def finish (v : Visible) (mode : Bool) (s : Slots) (k : Code) (x : Nat) :=
  let inc := perform v (increment s.index) fun _ => k
  perform v (write s.slot x) fun _ =>
    if mode then
      observe s.slot 8 fun h => LocalCLookupIO.seq (issue (suffix h)) inc
    else inc

structure Schedule where
  rev : Nat → Bool
  order : Nat → List Occ
  valid : ∀ n, legal labels needs (order n) = true

def loop (v : Visible) (c : Clock) (live mode : Bool) (s : Slots) (o : Schedule) : Nat → Code
  | 0 => test v s (o.rev 0) fun more => if more then .stop else .done ()
  | n+1 =>
    test v s (o.rev (n+1)) fun more =>
      if more then
        body v c live mode s (o.order (n+1)) (finish v mode s (loop v c live mode s o n))
      else .done ()

def execute (v : Visible) (c : Clock) (live mode : Bool) (s : Slots) (o : Schedule) :=
  perform v (write s.slot 0) fun _ =>
  perform v (write s.index 0) fun _ => loop v c live mode s o 8

variable {rev : Bool} {o : Schedule} {fuel : Nat}

theorem testInserts {k l : Bool → Code} (next : ∀ a, Inserts v (k a) (l a)) :
    Inserts v (test v s rev k) (test v s rev l) := by
  unfold test
  split <;> exact loadInserts (fun _ => loadInserts (fun _ => next _))

theorem finishInserts (x : Nat) (next : Inserts v raw obs) :
    Inserts v (finish v false s raw x) (finish v true s obs x) :=
  performInserts fun _ => .probe rfl fun _ =>
    prefixInserts issueInserts (performInserts fun _ => next)

theorem loopInserts : Inserts v (loop v c live false s o fuel) (loop v c live true s o fuel) := by
  induction fuel with
  | zero =>
    rw [loop, loop]
    apply testInserts
    intro more
    cases more
    · exact .done
    · exact .stop
  | succ n ih =>
    rw [loop, loop]
    apply testInserts
    intro more
    cases more
    · exact .done
    · exact bodyInserts (fun x => finishInserts x ih)

theorem executeInserts : Inserts v (execute v c live false s o) (execute v c live true s o) :=
  performInserts fun _ => performInserts fun _ => loopInserts

theorem guardCount (s : Slots) (m : Memory) (rev : Bool) : (guardEvents s m rev).length = 2 := by
  cases rev <;> rfl

theorem testEval {k : Bool → Code} (st : State v m s data i h bs)
    (next : Eval p (k (decide (0 < bs.length))) m f () u g es) :
    Eval p (test v s rev k) m f () u g (guardEvents s m rev ++ es) := by
  have same : decide (i < i+bs.length) = decide (0 < bs.length) := by simp
  cases rev
  · rw [test, if_neg (by decide)]
    apply loadEval st.index
    apply loadEval st.source.length
    rwa [same]
  · rw [test, if_pos rfl]
    apply loadEval st.source.length
    apply loadEval st.index
    rwa [same]

theorem finishEval {x : Nat} {e d : Effect} {w : Memory} {k : Code}
    (bound : x < 4)
    (slot : Stored v m s.slot x (write s.slot x) t e)
    (index : Stored v t s.index (i+1) (increment s.index) w d)
    (next : Eval p k w (if mode then send p f 5 (suffix x) else f) () u g es) :
    Eval p (finish v mode s k x) m f () u g
      (.access (write s.slot x) e :: .access (increment s.index) d :: es) := by
  apply storeEval slot
  cases mode
  · exact storeEval index next
  · rw [if_pos rfl]
    apply sampleEval slot.written
    exact prefixEval (suffixSafe v p t f bound) (storeEval index next)

theorem exitEval (p : Policy) (f : Files) (fuel : Nat) (st : State v m s data i h []) :
    Eval p (loop v c live mode s o fuel) m f () m f (guardEvents s m (o.rev fuel)) := by
  rw [← List.append_nil (guardEvents s m _)]
  cases fuel <;> rw [loop] <;> apply testEval st <;> exact .done

def record (p : Policy) (f : Files) (c : Clock) (data i h : Nat) (b : Byte) :=
  send p (emitted p f c i (data+i) b.val) 5 (suffix (step h b))

def bodyEvents (s : Slots) (m : Memory) (o : Schedule) (n data i h : Nat) (b : Byte) (e d : Effect) :=
  guardEvents s m (o.rev n) ++ events s m data i (o.order n) ++
    [Event.access (write s.slot (step h b)) e, .access (increment s.index) d]

theorem bodyCount (s : Slots) (m : Memory) (o : Schedule) (n data i h : Nat) (b : Byte)
    (e d : Effect) : (bodyEvents s m o n data i h b e d).length = 8 := by
  simp only [bodyEvents, List.length_append, guardCount, count s m data i (o.valid n)]
  rfl

theorem iteration {e d : Effect} {w : Memory}
    (st : State v m s data i h (b::bs)) (ok : Lookup c live)
    (slot : Stored v m s.slot (step h b) (write s.slot (step h b)) t e)
    (index : Stored v t s.index (i+1) (increment s.index) w d)
    (next : Eval p (loop v c live mode s o fuel) w
      (if mode then record p f c data i h b else f) () u g es) :
    Eval p (loop v c live mode s o (fuel+1)) m f () u g
      (bodyEvents s m o (fuel+1) data i h b e d ++ es) := by
  rw [loop, bodyEvents, List.append_assoc, List.append_assoc]
  apply testEval st
  rw [if_pos (by simp)]
  apply bodyEval st ok (o.valid (fuel+1))
  apply finishEval (arithmetic (b := b) st.bound).2.2 slot index
  cases mode <;> exact next

run_cmd do
  checkNativeProofAxioms ``testInserts
  checkNativeProofAxioms ``finishInserts
  checkNativeProofAxioms ``loopInserts
  checkNativeProofAxioms ``executeInserts
  checkNativeProofAxioms ``guardCount
  checkNativeProofAxioms ``testEval
  checkNativeProofAxioms ``finishEval
  checkNativeProofAxioms ``exitEval
  checkNativeProofAxioms ``bodyCount
  checkNativeProofAxioms ``iteration

end NativeProof.LocalCHash
