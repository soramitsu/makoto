import HostEchoAccepted

/-! Align the accepted counter with launch attempts. Between counted
    windows, the frame premise preserves slot 22. The event ledger records
    both outcomes of spawn and the corresponding completion increments. -/
namespace Makoto.S1.EchoCounter.Accepted
open Schema Raw.Full Tasks HostLive.StaticFlow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- A projection to ordinary counter actions. Successful reentry uses
    writable temporary slots, and all other transitions preserve accepted. -/
inductive History (f : Func) : Nat → Store → Prop where
  | first {s t} : writable s 22 → seed f s = .ok t → History f 0 t
  | other {n s t} : History f n s → t.locals[22]? = s.locals[22]? → History f n t
  | attempt {n s t} : History f n s → writable s 29 → writable s 30 →
      tick f s = .ok t → History f (n+1) t

variable {f : Func} {n : Nat} {s : Store}

theorem fits (n : Nat) : Raw.Data.inRange .U64 (min (n : Int) top) = true := by
  rw [rangeEq]
  change 0 ≤ min (n : Int) top ∧ min (n : Int) top < 2^64
  unfold top
  omega

theorem saturates (ok : accepts f = true) (run : History f n s) :
    s.locals[22]? = some (word (min (n : Int) top)) := by
  induction run with
  | first free seedOk =>
    obtain ⟨start,out⟩ := started ok free
    cases Except.ok.inj (seedOk.symm.trans start)
    exact out
  | other _ same ih => exact same.trans ih
  | @attempt n s t _ testOk dstOk ran ih =>
    obtain ⟨step,out,_⟩ := advance ok ih testOk dstOk (fits n)
    cases Except.ok.inj (ran.symm.trans step)
    rw [show min (min (n : Int) top + 1) top = min (↑(n+1) : Int) top by omega] at out
    exact out

/-- Every finite number of consecutive windows can execute from a
    frame with the three writable slots. -/
theorem possible (ok : accepts f = true) (free : writable s 22)
    (testOk : writable s 29) (dstOk : writable s 30) (n : Nat) :
    ∃ t, History f n t ∧ writable t 29 ∧ writable t 30 := by
  induction n with
  | zero =>
    obtain ⟨init,_⟩ := started ok free
    obtain ⟨_,_,other⟩ := installed free (wordLive 0)
    refine ⟨_,.first free init,?_,?_⟩
    · unfold writable
      rw [other 29 (by decide)]
      exact testOk
    · unfold writable
      rw [other 30 (by decide)]
      exact dstOk
  | succ n ih =>
    obtain ⟨u,prev,a,b⟩ := ih
    let x := min (n : Int) top
    let flag := bit (decide (x < top))
    let val := word (min (x+1) top)
    have old : u.locals[22]? = some (word x) := saturates ok prev
    obtain ⟨step,_,_⟩ := advance ok old a b (fits n)
    obtain ⟨_,flagOk,same⟩ := installed a (bitLive (decide (x < top)))
    have dest : writable (put u 29 flag) 30 := by
      unfold writable
      rw [same 30 (by decide)]
      exact b
    obtain ⟨_,savedOk,rest⟩ := installed dest (wordLive (min (x+1) top))
    have free' : writable (put (put u 29 flag) 30 val) 22 :=
      ⟨_,(rest 22 (by decide)).trans ((same 22 (by decide)).trans old),wordFree _⟩
    obtain ⟨_,_,saved⟩ := installed free' (wordLive (min (x+1) top))
    exact ⟨_,.attempt prev a b step,
      ⟨_,(saved 29 (by decide)).trans ((rest 29 (by decide)).trans flagOk),bitFree _⟩,
      ⟨_,(saved 30 (by decide)).trans savedOk,wordFree _⟩⟩

def verify (bs : List UInt8) : Bool :=
  (WindowRows.decode bs).any fun p => EchoMainRows.check p && p.fns[10]?.any accepts

structure Linked (p : Schema.Program) (f : Func) (events : EchoCounter.Site → Stmt) : Prop where
  rows : EchoMainRows.Rows p
  checked : EchoMainRows.check p = true
  slot : p.fns[10]? = some f
  valid : accepts f = true
  sites : locations p = some events
  read : ∀ a, recognize (events a) = some a

theorem linked {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f events, (∀ r, Raw.Represents bs r ↔ r = p) ∧ Linked p f events := by
  simp only [verify,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨p,decoded,check,f,slot,valid⟩ := ok
  have dec : WindowRows.decode bs = Raw.decodeAll bs := by
    simp only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [dec] at decoded
  have transfer := (Bool.and_eq_true_iff.mp check).2
  have detach := (Bool.and_eq_true_iff.mp transfer).2
  have core : EchoCounter.accepts p = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp detach).1).1).1
  simp only [EchoCounter.accepts,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,
    decide_eq_true_eq] at core
  obtain ⟨_,events,loc,recognition⟩ := core
  have rows := EchoMainRows.verified (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1
  refine ⟨p,f,events,Raw.uniqueAt decoded,rows,check,slot,valid,loc,fun a => recognition a ?_⟩
  cases a <;> simp

variable {Q F : Type} {m : Tasks.Machine Q V F} {r u v : Pool Q V}
  {j cell : Nat} {events : EchoCounter.Site → Stmt} {xs : List EchoCounter.Site}
  {waiting : Pending} {p : Schema.Program}

/-- No separately assumed slot-22 value. The upper bound is on the number
    of attempts, including synchronous failures, before observing shutdown. -/
theorem shutdown (same : Linked p f events)
    (machine : m.wrap cell = AtomicWords.add) (pos : 0 < j)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩)
    (run : Account m r j cell events n waiting xs u)
    (accepted : History f n s) (limit : n < 2^64)
    (loadOk : writable s 46) (cmpOk : writable s 47) :
    Reachable m (.running r) (.running u) ∧
    u.cells.read j = some ⟨.atomic,cell,word (total xs)⟩ ∧
    (decision f s (total xs) = .ok true ↔ waiting = []) := by
  have saved := saturates same.valid accepted
  have fit := fits n
  rw [show min (n : Int) top = n by unfold top; omega] at saved fit
  exact EchoCounter.shutdown machine pos same.read zero run saved fit loadOk cmpOk

theorem afterPoll {k : K Q} {mu : SharedCells.Handle} {q : Q} {tag : Nat}
    (same : Linked p f events)
    (machine : m.wrap cell = AtomicWords.add) (pos : 0 < j)
    (zero : r.cells.read j = some ⟨.atomic,cell,word 0⟩)
    (run : Account m r j cell events n waiting xs u)
    (accepted : History f n s) (limit : n < 2^64)
    (loadOk : writable s 46) (cmpOk : writable s 47)
    (live : u.tasks.read mainId = some (.live tag q))
    (call : request (refs .poll mu (EchoShared.counter j cell)) cell (events .poll) k =
      some (m.dispatch q))
    (fired : Fire m u mainId tag (m.dispatch q) (.running v)) :
    Reachable m (.running r) (.running v) ∧
    v.tasks.read mainId = some (.live tag (k 46 (word (total xs)))) ∧
    v.cells.read j = some ⟨.atomic,cell,word (total xs)⟩ ∧
    (decision f s (total xs) = .ok true ↔ waiting = []) := by
  obtain ⟨steps,resume,result⟩ := atPoll machine pos same.read zero (balance run).1 live call fired
  exact ⟨steps,resume,result,(shutdown same machine pos zero run accepted limit loadOk cmpOk).2.2⟩

#print axioms afterPoll
#print axioms saturates
#print axioms possible
#print axioms linked
#print axioms shutdown
end Makoto.S1.EchoCounter.Accepted
