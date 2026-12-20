import OperationalRetail
import HeapAccess

/-! Replay indirect stores against the checked allocation inventory. The
pointer carries its ID, even when the numeric address has been reused.
Apply the timeline theorems to a script while its table is live. Changes
of allocation epoch require a new table. Matching a host event to a
script, clock tick and captured ID is an external obligation. -/
namespace NiuePay.OperationalHeap
open OperationalMachine OperationalEffects
open HeapSafety (Memory Region write redeem resolve)
open HeapAccess (Store run)
open HeapEpoch (Stamp timeline current)
open HeapLayout (regions)
set_option autoImplicit false
set_option maxHeartbeats 4000000

def store : Event → Option Store
  | .heap owner id a true b => some ⟨owner,id,a,1,fun _ => b⟩
  | _ => none

variable {rs : List Region} {p : Script} {s : Slots} {x : Banks} {u : CPU}

theorem one (x : Banks) (a : Nat) (b : BitVec 8) :
    write x.heap a 1 (fun _ => b) = (x.poke a b).heap := by
  funext q
  simp only [write,Banks.poke]
  have eq : (a ≤ q ∧ q < a+1) ↔ q = a := by omega
  simp only [eq]

theorem append (rs : List Region) (before : Memory) (l r : List Store) :
    run rs before (l ++ r) = (run rs before l).bind (fun m => run rs m r) := by
  induction l generalizing before with
  | nil => rfl
  | cons e l ih =>
    rw [List.cons_append,run,run]
    cases redeem rs e.owner e.id e.addr e.bytes with
    | none => rfl
    | some a => exact ih _

theorem primitive {t : Frame} (op : Op) (done : (tick rs s x op).2 = some t) :
    run rs x.heap ((tick rs s x op).1.filterMap store) = some t.2.heap := by
  cases op with
  | pure f | read _ _ => cases done; rfl
  | write k f => cases k <;> cases done <;> rfl
  | checkByte e =>
    simp only [tick] at done ⊢
    cases h : OperationalStep.access s.v.mem e <;> rw [h] at done <;> cases done <;> rfl
  | load f d | store f g =>
    simp only [tick] at done ⊢
    cases h : s.v.mem (f s.file) <;> rw [h] at done <;> cases done <;> rfl
  | peek ptr d =>
    simp only [tick] at done ⊢
    cases h : ptr.target rs s (x.reg ptr.owner) <;> rw [h] at done <;> cases done <;> rfl
  | poke ptr f =>
    simp only [tick] at done ⊢
    cases h : ptr.target rs s (x.reg ptr.owner) with
    | none => rw [h] at done; cases done
    | some a =>
      rw [h] at done
      cases done
      simp [store,run,OperationalStorage.target h,one]

/-- The projected store log reproduces the entire post-heap, including
overlapping, idempotent and subsequently reversed writes. -/
theorem replay (done : (execute rs p (s,x)).2 = some u) :
    run rs x.heap ((execute rs p (s,x)).1.filterMap store) = some u.banks.heap := by
  induction p generalizing s x with
  | finish => cases done; rfl
  | trap => cases done
  | issue op tail ih =>
    rw [execute,join] at done ⊢
    cases h : (tick rs s x op).2 with
    | none => rw [h] at done; cases done
    | some t =>
      obtain ⟨v,y⟩ := t
      rw [h] at done
      simp only [List.filterMap_append,append,primitive op h,Option.bind_some]
      exact ih done
  | branch f l r ih il =>
    cases h : f s.file <;> simp only [execute,h,Bool.false_eq_true,↓reduceIte,
      List.filterMap_cons,store] at done ⊢
    · exact il done
    · exact ih done

theorem step {prog : Program} {t : CPU} {w : Nat}
    (fetch : HiddenSupport.fetch t.view = some w)
    (done : (machine prog).step t = some u) :
    run (prog t.view w).regions t.banks.heap ((cycle prog t).1.filterMap store) =
      some u.banks.heap := by
  change (cycle prog t).2 = some u at done
  by_cases m : t.banks.control 27 = 0
  · simp only [cycle,m,if_true,afterFetch,fetch,List.filterMap_cons,store] at done ⊢
    exact replay done
  · simp [cycle,m] at done

variable {owner id a : Nat} {dir : Bool} {b : BitVec 8}

def Rooted (owner id a : Nat) (dir : Bool) (b : BitVec 8) (log : List Event) : Prop :=
  ∃ before base after, log = before ++ .read (.reg owner) base :: .heap owner id a dir b :: after

theorem rootStep (op : Op) (hit : Event.heap owner id a dir b ∈ (tick rs s x op).1) :
    Rooted owner id a dir b (tick rs s x op).1 := by
  cases op with
  | pure | read | write => simp [tick] at hit
  | checkByte | load | store =>
    simp only [tick] at hit
    split at hit <;> simp at hit
  | peek ptr d | poke ptr f =>
    simp only [tick] at hit ⊢
    cases h : ptr.target rs s (x.reg ptr.owner) with
    | none => simp [h] at hit
    | some addr =>
      simp [h] at hit
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hit
      exact ⟨[],_,[],rfl⟩

private theorem left {l : List Event} (pre : List Event) (h : Rooted owner id a dir b l) :
    Rooted owner id a dir b (pre ++ l) := by
  obtain ⟨front,base,back,rfl⟩ := h
  exact ⟨pre++front,base,back,(List.append_assoc ..).symm⟩

private theorem right {l : List Event} (post : List Event) (h : Rooted owner id a dir b l) :
    Rooted owner id a dir b (l ++ post) := by
  obtain ⟨front,base,back,rfl⟩ := h
  exact ⟨front,base,back++post,List.append_assoc ..⟩

/-- The hidden demand is an actual event immediately before the heap
access. This covers loads, stores and the prefix of a failed script. -/
theorem origin (hit : Event.heap owner id a dir b ∈ (execute rs p (s,x)).1) :
    Rooted owner id a dir b (execute rs p (s,x)).1 := by
  induction p generalizing s x with
  | finish | trap => cases hit
  | issue op tail ih =>
    rw [execute,join] at hit ⊢
    cases h : (tick rs s x op).2 with
    | none => rw [h] at hit; exact rootStep op hit
    | some u =>
      obtain ⟨v,y⟩ := u
      rw [h] at hit
      rcases List.mem_append.mp hit with first | later
      · exact right _ (rootStep op first)
      · exact left _ (ih (s := v) (x := y) later)
  | branch f l r ih il =>
    cases h : f s.file <;> simp only [execute,h,Bool.false_eq_true,↓reduceIte,
      List.mem_cons] at hit ⊢ <;> rcases hit with bad | hit <;> try cases bad
    · exact left [.branch false] (il hit)
    · exact left [.branch true] (ih hit)

variable {prog : Program} {t : CPU} {w : Nat}

theorem rooted (hit : Event.heap owner id a dir b ∈ (cycle prog t).1) :
    Rooted owner id a dir b (cycle prog t).1 := by
  by_cases mode : t.banks.control 27 = 0
  · simp only [cycle,mode,if_true,afterFetch] at hit ⊢
    cases fetch : HiddenSupport.fetch t.view with
    | none => simp [fetch] at hit
    | some word =>
      rw [fetch] at hit
      rcases List.mem_cons.mp hit with bad | mem
      · cases bad
      exact left [.read (.control 27) 0] (origin (s := slots t.view) (x := t.banks)
        (rs := (prog t.view word).regions) (p := (prog t.view word).code) mem)
  · simp [cycle,mode] at hit

theorem supported (source : Sourced prog) (site : HiddenSupport.selected t.view)
    (hit : Event.heap owner id a dir b ∈ (cycle prog t).1) :
    owner ∈ HiddenRegisters.support ∧ owner ∉ HiddenRegisters.excluded := by
  obtain ⟨before,base,after,eq⟩ := rooted hit
  have used : HiddenState.Action.demand (.reg owner) ∈
      HiddenState.actions (machine prog) (decoder prog) t := by
    rw [actions,eq]
    exact List.mem_filterMap.mpr ⟨.read (.reg owner) base,
      List.mem_append_right _ List.mem_cons_self,rfl⟩
  have h : owner ∈ HiddenRegisters.support :=
    HiddenState.branch (HiddenDispatch.dispatch (static source) t.view site) t.banks.cells
      (.demand (.reg owner)) used
  exact ⟨h,HiddenState.disjoint h⟩

variable {start : Stamp} {changes : List Stamp} {i j k n : Nat}

theorem certified (ok : timeline n start changes = true) (hi : i < n)
    (fetch : HiddenSupport.fetch t.view = some w)
    (table : (prog t.view w).regions = regions (current start changes i))
    (hit : Event.heap owner id a dir b ∈ (cycle prog t).1) :
    a < 2^64 ∧ redeem (regions (current start changes i)) owner id a 1 = some a ∧
    HeapLayout.Root owner (HeapLayout.row (current start changes i) owner) ∧
    ∀ other pos len base j, resolve (regions (current start changes i)) other pos len =
      some base → other ≠ owner → j < len → a ≠ base+j := by
  obtain ⟨accept,valid⟩ := HeapAccess.atTick ok hi
  by_cases m : t.banks.control 27 = 0
  · simp only [cycle,m,if_true,afterFetch,fetch,table,List.mem_cons] at hit
    obtain bad | h := hit
    · cases bad
    obtain ⟨small,allowed,separate⟩ := OperationalStorage.safe valid h
    obtain ⟨_,r,mem,_,eq,_⟩ := HeapSafety.redeemed.mp allowed
    refine ⟨small,allowed,?_,separate⟩
    rw [← eq]
    exact (HeapLayout.origin accept mem).2.1
  · simp [cycle,m] at hit

theorem reuse (ok : timeline n start changes = true) (ij : i ≤ j) (jk : j ≤ k) (hk : k < n)
    {r q : Region} (old : r ∈ regions (current start changes i))
    (new : q ∈ regions (current start changes j)) (base : r.base = q.base) (diff : r.id ≠ q.id)
    (fetch : HiddenSupport.fetch t.view = some w)
    (table : (prog t.view w).regions = regions (current start changes k)) :
    Event.heap r.owner r.id a dir b ∉ (cycle prog t).1 := by
  intro hit
  have live := (certified ok hk fetch table hit).2.1
  rw [HeapAccess.reuse ok ij jk hk old new base diff] at live
  cases live

theorem frame (ok : timeline n start changes = true) (hi : i < n)
    (fetch : HiddenSupport.fetch t.view = some w)
    (table : (prog t.view w).regions = regions (current start changes i))
    (done : (machine prog).step t = some u)
    (quiet : ∀ e ∈ (cycle prog t).1.filterMap store, e.owner ≠ owner)
    {addr len : Nat} (ref : resolve (regions (current start changes i)) owner addr len = some a)
    (hj : j < len) :
    u.banks.heap (a+j) = t.banks.heap (a+j) := by
  have stores := step fetch done
  rw [table] at stores
  exact HeapAccess.outside (HeapAccess.atTick ok hi).2 stores quiet ref hj

/-- Every indirect data access in the qualified execution names a
retained owner and a live allocation of that owner's checked row. -/
theorem recorded {states : Nat → CPU} {fixed : SegmentRetail.Bytes}
    (source : Sourced prog) (ref : OperationalRetail.Reference prog states fixed)
    (ok : timeline n start changes = true) (hi : i < 20069979) (tick : j < n)
    (fetch : HiddenSupport.fetch (states i).view = some w)
    (table : (prog (states i).view w).regions = regions (current start changes j))
    (hit : Event.heap owner id a dir b ∈ (cycle prog (states i)).1) :
    owner ∉ HiddenRegisters.excluded ∧ a < 2^64 ∧
      redeem (regions (current start changes j)) owner id a 1 = some a ∧
      HeapLayout.Root owner (HeapLayout.row (current start changes j) owner) := by
  have ev := OperationalRetail.evidence ref
  have bound : i ≤ SegmentRetail.offset 33 := by rw [ContinuousRetail.offsets.2.2.1]; omega
  have site := RetailExecution.visits ev _ hi _
    (ContinuousRetail.through (RetailMonitor.trajectory ev.monitor ev.domain) bound)
  obtain ⟨small,allowed,root,_⟩ := certified ok tick fetch table hit
  exact ⟨(supported source site hit).2,small,allowed,root⟩

private def exampleTable : List Region := [⟨4,1,5,1392,4096,16,8,4104,8⟩]
private def exampleBanks : Banks := ⟨fun _ => 4104,fun _ => 0,fun _ => 0,fun _ => 0⟩

private def test (owner id off expect : Nat) : Script :=
  let ptr : Pointer := ⟨owner,fun _ => id,fun _ => off⟩
  .issue (.poke ptr (fun _ => 7)) (.issue (.peek ptr 1)
    (.branch (fun f => decide (f.tmp 1 = expect)) .finish .trap))

/-- A valid dependency, wrong owner, retired ID, one-past-end and
a branch fault after an already logged store. -/
theorem controls (s : Slots) :
    let go := fun p => execute exampleTable p (s,exampleBanks)
    ((go (test 4 1392 7 7)).2.map (fun u => u.banks.heap 4111)) = some 7 ∧
    go (test 3 1392 7 7) = ([.read (.reg 3) 4104],none) ∧
    go (test 4 1391 7 7) = ([.read (.reg 4) 4104],none) ∧
    go (test 4 1392 8 7) = ([.read (.reg 4) 4104],none) ∧
    go (test 4 1392 7 8) =
      ([.read (.reg 4) 4104,.heap 4 1392 4111 true 7,
        .read (.reg 4) 4104,.heap 4 1392 4111 false 7,.branch false],none) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms one
#print axioms append
#print axioms primitive
#print axioms replay
#print axioms step
#print axioms rootStep
#print axioms origin
#print axioms rooted
#print axioms supported
#print axioms certified
#print axioms reuse
#print axioms frame
#print axioms recorded
#print axioms controls
end NiuePay.OperationalHeap
