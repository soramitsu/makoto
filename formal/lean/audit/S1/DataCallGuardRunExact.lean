import DataCallGuardRunTail

/-! A complete fault and return table for the actual wire program.
    In particular the second index is never checked after the first
    miss. Every driver turn can independently exhaust its fuel. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
open Schema Goal
open Generic (array octet byteOk inputSize)
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

variable {xs : List UInt8} {i j : Nat} {b : Budget} {n : Nat}

def atSecond (b : Budget) (n : Nat) (h : Small xs i j) (left : i < xs.length) : Report :=
  pay b n 1 1 <|
    if right : j < xs.length then
      pay b (n-1) 2 2 (pay b (n-2) 3 3 (armResult b (n-3) h left right))
    else .refused .bounds 1 2

def atFirst (b : Budget) (n : Nat) (h : Small xs i j) : Report :=
  pay b n 0 0 <|
    if left : i < xs.length then atSecond b (n-1) h left
    else .refused .bounds 0 1

def expected (b : Budget) (n : Nat) (h : Small xs i j) : Report :=
  if b.depth = 0 then .refused .limit 0 0 else atFirst b n h

def execution (b : Budget) (n : Nat) (xs : List UInt8) (i j : Nat) :=
  entryAt (bytes.length+1) bytes 1 (Generic.values xs i j) b n

theorem checkedOne (h : Small xs i j) (left : i < xs.length) :
    seenAt b n (cfg 1) (firstStore xs i j) = atSecond b n h left := by
  unfold atSecond
  by_cases right : j < xs.length
  · rw [dif_pos right]
    refine turn (early 1 (by decide)).1 (second right b) (shapedSecond h) ((early 1 (by decide)).2 b) ?_
    refine turn (early 2 (by decide)).1 (cmp xs i j b) (shapedTest h _) ((early 2 (by decide)).2 b) ?_
    exact comparedAt h left right
  · rw [dif_neg right]
    exact bad (early 1 (by decide)).1 (secondFail right b)

theorem staged (h : Small xs i j) :
    seenAt b n (cfg 0) (startStore xs i j) = atFirst b n h := by
  unfold atFirst
  by_cases left : i < xs.length
  · rw [dif_pos left]
    exact turn (early 0 (by decide)).1 (first left b) (shapedFirst h) ((early 0 (by decide)).2 b)
      (checkedOne h left)
  · rw [dif_neg left]
    exact bad (early 0 (by decide)).1 (firstFail left b)

theorem exactReport (h : Small xs i j) (b : Budget) (n : Nat) :
    report (execution b n xs i j) = expected b n h := by
  rw [execution,entryRead decoded,expected]
  split
  · rename_i depth
    rw [enter,if_pos depth]
    rfl
  · rename_i depth
    rw [starts (begins h (Nat.pos_of_ne_zero depth))]
    exact staged h

def Returned (z : Calls.Result) (b : Budget) (n : Nat) (xs : List UInt8) (i j ticks : Nat) (value : Value)
    (slice : Option Value) : Prop :=
  ∃ out, z = .success out ∧
    Ensures P 1 (Generic.values xs i j) b n out ∧ Lengths P F (Generic.values xs i j) out ∧
    out.state.ticks = ticks ∧ out.value = value ∧ out.memory.live.store.locals[0]? = slice

def Agrees (z : Calls.Result) (b : Budget) (n : Nat) (xs : List UInt8) (i j : Nat) : Report → Prop
  | .done ticks value slice => Returned z b n xs i j ticks value slice
  | .refused why site ticks => z = .rejected why site ticks

theorem classified {z : Calls.Result} {r : Report} (shows : report z = r)
    (ok : (∃ out, z = .success out ∧ Ensures P 1 (Generic.values xs i j) b n out ∧
      Lengths P F (Generic.values xs i j) out) ∨
      ∃ why k ticks, z = .rejected why k ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) :
    Agrees z b n xs i j r := by
  subst r
  rcases ok with ⟨out,rfl,safe,len⟩ | ⟨why,k,ticks,rfl,_⟩
  · exact ⟨out,rfl,safe,len,rfl,rfl,rfl⟩
  · rfl

theorem result (h : Small xs i j) (b : Budget) (n : Nat) :
    (∀ q, Represents bytes q ↔ q = P) ∧ Agrees (execution b n xs i j) b n xs i j (expected b n h) := by
  obtain ⟨unique,ok⟩ := Swap.run (b := b) (n := n) h.len h.left h.right
  exact ⟨unique,classified (b := b) (n := n) (xs := xs) (i := i) (j := j) (exactReport h b n) ok⟩

#print axioms checkedOne
#print axioms staged
#print axioms exactReport
#print axioms result
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
