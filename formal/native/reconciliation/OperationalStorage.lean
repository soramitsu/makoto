import OperationalEffects

/-! Event accounting at the primitive and instruction levels. Every
successful heap byte operation is mediated by the allocation table for
that instruction. The table need not stay constant across instructions.
Even a later fault cannot excuse an earlier unmediated access. -/
namespace NiuePay.OperationalStorage
open OperationalMachine OperationalEffects
open OperationalStep (applyEvents)
open HeapSafety (Region Valid redeem)
open SegmentReplay (Addr)
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {rs : List Region} {p : Script} {s : Slots} {x : Banks}

def admitted (rs : List Region) : Event → Prop
  | .heap owner id a _ _ => redeem rs owner id a 1 = some a
  | _ => True

theorem target {ptr : Pointer} {base a : Nat}
    (hit : ptr.target rs s base = some a) :
    redeem rs ptr.owner (ptr.id s.file) a 1 = some a := by
  have eq := (HeapSafety.redeemed.mp hit).1
  change base + ptr.offset s.file = a at eq
  unfold Pointer.target at hit
  rw [eq] at hit
  exact hit

theorem primitive (op : Op) : ∀ e ∈ (tick rs s x op).1, admitted rs e := by
  cases op with
  | pure f => simp [tick]
  | read r d | write r f => simp [tick,admitted]
  | checkByte e | load f d | store f g =>
    simp only [tick]
    split <;> simp [admitted]
  | peek ptr d | poke ptr f =>
    simp only [tick]
    split
    · simp [admitted]
    next hit => simp [admitted,target hit]

theorem mediated : ∀ e ∈ (execute rs p (s,x)).1, admitted rs e := by
  induction p generalizing s x with
  | finish | trap => simp [execute]
  | issue op tail ih =>
    rw [execute,join]
    split
    · exact primitive op
    next a h =>
      obtain ⟨u,y⟩ := a
      intro e hit
      rcases List.mem_append.mp hit with pre | rest
      · exact primitive op e pre
      · exact ih (s := u) (x := y) e rest
  | branch f l r ih il =>
    simp only [execute]
    intro e hit
    rcases List.mem_cons.mp hit with rfl | rest
    · trivial
    · split at rest
      · exact ih e rest
      · exact il e rest

theorem safe (v : Valid rs) {owner id a : Nat} {b : BitVec 8} {d : Bool}
    (hit : Event.heap owner id a d b ∈ (execute rs p (s,x)).1) :
    a < 2^64 ∧ redeem rs owner id a 1 = some a ∧
      ∀ other pos len base j, HeapSafety.resolve rs other pos len = some base →
        other ≠ owner → j < len → a ≠ base+j := by
  have ok : redeem rs owner id a 1 = some a := mediated _ hit
  have live := HeapSafety.live ok
  have small := HeapSafety.bounded v live (Nat.zero_lt_succ 0)
  rw [Nat.add_zero] at small
  refine ⟨small,ok,?_⟩
  intro other pos len base j alt diff hj
  exact HeapSafety.disjoint v live alt (Ne.symm diff) (Nat.zero_lt_succ 0) hj

theorem stale {id owner a : Nat} {b : BitVec 8} {d : Bool}
    (dead : ∀ r ∈ rs, r.id ≠ id) :
    Event.heap owner id a d b ∉ (execute rs p (s,x)).1 := by
  intro hit
  have ok : redeem rs owner id a 1 = some a := mediated _ hit
  rw [HeapSafety.retired dead] at ok
  cases ok

private theorem heapOfAssign {a : Nat} {e : Event} {args : List HiddenState.Cell}
    (h : action e = some (.assign (.privateCell a) args)) :
    ∃ owner id b, e = .heap owner id a true b := by
  cases e with
  | read | memory | branch => cases h
  | write k n => cases k <;> cases h
  | heap owner id addr dir b =>
    cases dir with
    | false => cases h
    | true => cases h; exact ⟨_,_,_,rfl⟩

/-- A changed byte entails an actual mediated store to that address.
The converse need not hold for idempotent or subsequently undone stores. -/
theorem heapChange {u : CPU} {a : Nat}
    (success : (execute rs p (s,x)).2 = some u)
    (diff : u.banks.heap a ≠ x.heap a) :
    ∃ owner id b, Event.heap owner id a true b ∈ (execute rs p (s,x)).1 := by
  apply Classical.byContradiction
  intro no
  have noStore : HiddenState.Preserved (fun k => k = .privateCell a)
      (HiddenState.eval (compile rs p s) x.cells).1 := by
    intro k args hit eq
    subst k
    rw [refinement] at hit
    obtain ⟨e,mem,h⟩ := List.mem_filterMap.mp hit
    obtain ⟨owner,id,b,rfl⟩ := heapOfAssign h
    exact no ⟨owner,id,b,mem⟩
  have ok : (HiddenState.eval (compile rs p s) x.cells).2 = some (u.view,u.banks.cells) := by
    rw [refinement,observe,success]
    rfl
  have same : (u.banks.heap a).toNat = (x.heap a).toNat :=
    HiddenState.frame noStore ok (.privateCell a) rfl
  exact diff (BitVec.eq_of_toNat_eq same)

theorem isolated {u : CPU} {base len owner pos j : Nat}
    (v : Valid rs) (success : (execute rs p (s,x)).2 = some u)
    (ok : HeapSafety.resolve rs owner pos len = some base) (hj : j < len)
    (quiet : ∀ id a b, Event.heap owner id a true b ∉ (execute rs p (s,x)).1) :
    u.banks.heap (base+j) = x.heap (base+j) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨other,id,b,mem⟩ := heapChange success h
  by_cases eq : owner = other
  · subst other; exact quiet id _ _ mem
  · exact (safe v mem).2.2 owner pos len base j ok eq hj rfl

theorem tickBytes (op : Op) {t : Frame} (done : (tick rs s x op).2 = some t) :
    applyEvents s.v.mem ((tick rs s x op).1.filterMap data) = some t.1.v.mem := by
  cases op with
  | pure f | read _ _ | write _ _ => cases done; rfl
  | checkByte e =>
    simp only [tick] at done ⊢
    cases h : OperationalStep.access s.v.mem e with
    | none => rw [h] at done; cases done
    | some m =>
      rw [h] at done
      cases done
      change applyEvents _ [e] = _
      rw [OperationalStep.next,h]
      rfl
  | load f d | store f g =>
    simp only [tick] at done ⊢
    cases h : s.v.mem (f s.file) with
    | none => rw [h] at done; cases done
    | some b =>
      rw [h] at done
      cases done
      simp [data,OperationalStep.next,OperationalStep.access,h,OperationalStep.beginReplay,
        Slots.memory,Slots.temp]
  | peek ptr d | poke ptr f =>
    simp only [tick] at done ⊢
    cases h : ptr.target rs s (x.reg ptr.owner) <;> rw [h] at done <;> cases done <;> rfl

theorem scriptBytes {u : CPU}
    (success : (execute rs p (s,x)).2 = some u) :
    applyEvents s.v.mem ((execute rs p (s,x)).1.filterMap data) = some u.view.mem := by
  induction p generalizing s x with
  | finish => cases success; rfl
  | trap => cases success
  | issue op tail ih =>
    rw [execute,join] at success ⊢
    cases h : (tick rs s x op).2 with
    | none => rw [h] at success; cases success
    | some t =>
      obtain ⟨v,y⟩ := t
      rw [h] at success
      simp only [List.filterMap_append,OperationalStep.append,tickBytes op h,Option.bind_some]
      exact ih success
  | branch f l r ih il =>
    cases h : f s.file <;> simp only [execute,h,Bool.false_eq_true,↓reduceIte,
      List.filterMap_cons,data] at success ⊢
    · exact il success
    · exact ih success

variable {prog : Program} {t u : CPU}

theorem cycleBytes (success : (machine prog).step t = some u) :
    applyEvents t.view.mem ((cycle prog t).1.filterMap data) = some u.view.mem := by
  change (cycle prog t).2 = some u at success
  by_cases m : t.banks.control 27 = 0
  · simp only [cycle,m,if_true,afterFetch,List.filterMap_cons,data] at success ⊢
    cases h : HiddenSupport.fetch t.view with
    | none => rw [h] at success; cases success
    | some w =>
      rw [h] at success
      exact scriptBytes (s := slots t.view) (x := t.banks)
        (rs := (prog t.view w).regions) (p := (prog t.view w).code) success
  · simp [cycle,m] at success

theorem changed (success : (machine prog).step t = some u)
    {a : Addr} (h : u.view.mem a ≠ t.view.mem a) :
    ∃ b, Event.memory ⟨true,a,b⟩ ∈ (cycle prog t).1 := by
  obtain ⟨⟨w,p,b⟩,hit,rfl,rfl⟩ := OperationalStep.writeOfChange (cycleBytes success) h
  obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp hit
  cases e <;> cases eq
  exact ⟨b,mem⟩

#print axioms target
#print axioms primitive
#print axioms mediated
#print axioms safe
#print axioms stale
#print axioms heapChange
#print axioms isolated
#print axioms tickBytes
#print axioms scriptBytes
#print axioms cycleBytes
#print axioms changed
end NiuePay.OperationalStorage
