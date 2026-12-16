import SeedDriver

/-!
The seven returned totals are independent of the old contents of memory
and the generator's initial registers and scratch. This observation does
not extend to the receipt bytes. The first payment's absent effective time
still carries the word originally at scratch offset 176 on return.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
attribute [local irreducible] walk run Retail.generate Retail.receipt start
  Encoding.write advance Image.accepts build execute traverse paid cell

private theorem pairEq {h l h' l' : Word}
    (e : NiuePay.Batch.wide h l = NiuePay.Batch.wide h' l') : h = h' ∧ l = l' := by
  have := l.isLt
  have := l'.isLt
  unfold NiuePay.Batch.wide at e
  constructor <;> apply BitVec.eq_of_toNat_eq <;> omega

theorem uniqueTotals {before left right : Totals} {sum : (Row → Nat) → Nat}
    (a : Sums before left sum) (b : Sums before right sum) : left = right := by
  have m := BitVec.eq_of_toNat_eq (a.maintenanceReceipts.trans b.maintenanceReceipts.symm)
  have s := pairEq (a.scheduled.trans b.scheduled.symm)
  have c := pairEq (a.collected.trans b.collected.symm)
  have w := pairEq (a.waived.trans b.waived.symm)
  have p := BitVec.eq_of_toNat_eq (a.paymentReceipts.trans b.paymentReceipts.symm)
  have q := pairEq (a.qualifying.trans b.qualifying.symm)
  have f := pairEq (a.paymentCollected.trans b.paymentCollected.symm)
  cases left
  cases right
  simp only [Totals.mk.injEq]
  exact ⟨m,s.1,s.2,c.1,c.2,w.1,w.2,p,q.1,q.2,f.1,f.2⟩

structure Inputs where
  space : Initialized.Arena
  state : State
  old : Memory
  regs : Regs
  slide : Word
  noise : Physical.Send.Noise

def result (i : Inputs) :=
  execute Image.words Image.constants i.space i.state i.old i.regs i.slide i.noise

def totals (i : Inputs) : Option Totals := do
  let .ok ret ← result i | none
  readTuple ret.mem (destination i.space.s)

private theorem observed (i : Inputs) :
    ∃ t, totals i = some t ∧
      Sums Plan.blank t (fun w => (((Retail.generate 1000000 Retail.seed).map project).map w).sum) := by
  obtain ⟨_,_,_,t,_,ok,tuple,sums,_⟩ := linked i.space i.state i.old i.regs i.slide i.noise
  refine ⟨t,?_,sums⟩
  rw [totals, result, ok]
  exact tuple

theorem independent (i j : Inputs) :
    ∃ t, totals i = some t ∧ totals j = some t := by
  obtain ⟨left,lhs,a⟩ := observed i
  obtain ⟨right,rhs,b⟩ := observed j
  exact ⟨left,lhs,rhs.trans (congrArg some (uniqueTotals b a))⟩

private theorem headBytes {p base : Word} {s t out : State} {old m : Memory} (n : Nat)
    (ready : Ready s base p (BitVec.ofNat 64 (n+1+1)))
    (room : p.toNat + (n+1+1)*160 < 2^64)
    (hit : traverse s = some t) (done : walk (n+1+1) s old = some (out,m))
    (k : Nat) (hk : k < 154) : m (offset p k) = some (cell t k) := by
  obtain ⟨v,got,pos,next,_,_,exit⟩ := one (n+1) ready (by omega)
  have addr : (p+160).toNat = p.toNat + 160 := position (addr := p) (k := 160) (by omega)
  obtain ⟨last,fill,rest,_⟩ := generated n next (by omega) (commit old p (cell v))
  have step := runEq traverse (n+1) got pos exit old
  rw [if_neg (Nat.succ_ne_zero _)] at step
  unfold walk at done rest
  have same := (done.symm.trans step).trans rest
  cases Option.some.inj same
  cases Option.some.inj (got.symm.trans hit)
  have off : (offset p k).toNat = p.toNat+k := position (by omega)
  rw [Encoding.outside (by
    intro inside
    have lo : (p+160).toNat ≤ (offset p k).toNat := inside.1
    omega)]
  rw [commit, off, if_pos (by omega), Nat.add_sub_cancel_left]

private theorem firstPayment (p : Word) (s : State) :
    traverse (start p s) = some (paid (start p s)) ∧ (start p s).stk 176 = s.stk 176 := by
  obtain ⟨h, seed⟩ := prepared p s
  have fee : (Retail.next Retail.seed).1 % 5 ≠ 0 := by decide
  rw [branch h, a, seed, if_neg fee]
  exact ⟨rfl,by unfold start; rfl⟩

private theorem inactive {s : State} {base p left : Word}
    (ready : Ready s base p left) (k : Nat) (hk : k < 8) :
    cell (paid s) (8+k) = lane (s.stk 176) k := by
  rw [stored (feeFields ready) _ (by omega), Encoding.field, if_pos (by omega : 8+k < 120),
    show (8+k)/8 = 1 by omega, show (8+k)%8 = k by omega, ← (reused s).1]
  rfl

theorem retained (i : Inputs) :
    ∃ ret, result i = some (.ok ret) ∧ read64 ret.mem (offset i.space.p 8) = some (i.state.stk 176) := by
  obtain ⟨out,m,ret,_,done,ok,_,_,_,_,safe⟩ :=
    linked i.space i.state i.old i.regs i.slide i.noise
  refine ⟨ret,ok,?_⟩
  rw [build, if_pos Image.matched] at done
  have ready := (prepared i.space.p i.state).1
  obtain ⟨hit,same⟩ := firstPayment i.space.p i.state
  have room := i.space.room
  apply littleEndian
  intro k hk
  have address : offset (offset i.space.p 8) k = offset i.space.p (8+k) := by
    rw [offset, offset, offset, BitVec.ofNat_add, BitVec.add_assoc]
  have inside : (receipts i.space.p).contains (offset i.space.p (8+k)) := by
    change i.space.p.toNat ≤ _ ∧ _ < i.space.p.toNat + 160000000
    rw [position (by omega)]
    omega
  rw [address, safe _ inside, headBytes 999998 ready room hit done _ (by omega),
    inactive ready k hk, same]

#print axioms uniqueTotals
#print axioms independent
#print axioms retained
end NiuePay.A64.Deferred.Capture.Generator
