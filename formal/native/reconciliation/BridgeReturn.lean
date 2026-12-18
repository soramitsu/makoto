import BridgeBank
import BridgeView
import BridgeMemory

/-!
Use the length loaded from the first live header. Submit the actual
memory and resume only at the caller's fallthrough. The caller sees
the register count and low status byte. It learns the new balances
only through a read of the physical ledger after the call.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory DescriptorMemory
open DeltaStream (shape)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option format.width 200
attribute [local irreducible] run Linked.call

structure Reply where
  count : Word
  status : Nat
  regs : Generator.State
  mem : Memory

def submit (sp slide : Word) (g : Generator.State) (m : Memory)
    (unknown : Nat → Nat → Word) : Option Reply := do
  let len ← read64 m (offset (columns sp) 16)
  let (target,lr) ← dispatch slide
  if target ≠ slide + 0x10000755c then none
  else
    let (ret,z,post) ← run slide (enter sp lr len g) m unknown
    if ret.target ≠ slide + 0x100000fd0 ∨ ret.sp ≠ sp then none
    else some ⟨ret.count,ret.code.toNat % 256,leave g ret z,post⟩

variable {sp : Word} {b : Bases} {v old : Vectors} {m post : Memory} {s : Totals}
  {rs : List Receipt}

theorem preserved (h : State sp v b m s) {t : Totals}
    (rep : RecordMemory.Represents post (record sp) t)
    (diff : ∀ q : Word, (q.toNat < sp.toNat - 304 ∨ sp.toNat ≤ q.toNat) →
        ¬(totalsArea (record sp)).contains q → post q = m q) :
    State sp v b post t ∧
    (∀ k, k < 768 → (k < 128 ∨ 224 ≤ k) → post (offset sp k) = m (offset sp k)) ∧
    (∀ c, c < 8 → ∀ q, (allocation v b c).contains q → post q = m q) := by
  have data := h.layout.mirrors h.data diff
  refine ⟨⟨h.layout,h.space,h.layout.headers h.header diff,data,rep⟩,?_,?_⟩
  · intro k hk miss
    apply diff
    · right
      rw [h.layout.position hk]
      omega
    change ¬((offset sp 128).toNat ≤ _ ∧ _ < (offset sp 128).toNat + 96)
    rw [h.layout.position (by decide),h.layout.position hk]
    omega
  · intro c hc q hit
    exact (data c hc q hit).trans (h.data c hc q hit).symm

theorem bytes (h : State sp v b m s) (a : Allocated old b) (reuse : Reused old v rs)
    (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap) (small : rs.length ≤ 65535) :
    read64 m (offset (columns sp) 16) = some (BitVec.ofNat 64 rs.length) ∧
    Backing m b (shape rs.length) (rs.map project) := by
  have n := (Pusher.before h.header (Pusher.increment v) 0 (by decide)).1
  rw [reuse.size 0 (by decide)] at n
  exact ⟨n,Pusher.exposed reuse a h.data fits small⟩

theorem returned {g : Generator.State} {slide len : Word} {unknown : Nat → Nat → Word}
    {out : Outcome Totals}
    (load : read64 m (offset (columns sp) 16) = some len)
    (ran : let y := enter sp (slide + 0x100000fd0) len g
           run slide y m unknown = some (resume y out, live y slide out, post))
    (byte : out.code ≤ 7) :
    submit sp slide g m unknown = some ⟨out.accepted,out.code,g,post⟩ := by
  let y := enter sp (slide + 0x100000fd0) len g
  have status : (BitVec.ofNat 64 out.code).toNat % 256 = out.code := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : out.code < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have bank := restored g sp (slide + 0x100000fd0) len slide out
  unfold submit
  refine Option.bind_eq_some_iff.mpr ⟨_,load,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,linked slide,?_⟩
  dsimp only
  rw [if_neg (show ¬ (slide + 0x10000755c ≠ slide + 0x10000755c) from fun h => h rfl)]
  refine Option.bind_eq_some_iff.mpr ⟨_,ran,?_⟩
  have back : ¬((resume y out).target ≠ slide + 0x100000fd0 ∨ (resume y out).sp ≠ sp) :=
    fun bad => bad.elim (fun h => h bank.1) (fun h => h bank.2.1)
  rw [if_neg back]
  change some (Reply.mk out.accepted ((BitVec.ofNat 64 out.code).toNat % 256)
    (leave g (resume y out) (live y slide out)) post) = _
  rw [status,show leave g (resume y out) (live y slide out) = g from bank.2.2]

theorem issued (h : State sp v b m s) (a : Allocated old b) (reuse : Reused old v rs)
    (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap) (small : rs.length ≤ 65535)
    (slide : Word) (g : Generator.State) (unknown : Nat → Nat → Word) :
    ∃ (out : Outcome Totals) (post : Memory), submit sp slide g m unknown = some ⟨out.accepted,out.code,g,post⟩ ∧
      State sp v b post out.totals ∧ Linked.call (shape rs.length) s (rs.map project) = some out ∧
      BatchPost (shape rs.length) s (rs.map project) out ∧
      (∀ k, k < 768 → (k < 128 ∨ 224 ≤ k) → post (offset sp k) = m (offset sp k)) ∧
      (∀ c, c < 8 → ∀ q, (allocation v b c).contains q → post q = m q) := by
  obtain ⟨load,src⟩ := bytes h a reuse fits small
  let len := BitVec.ofNat 64 rs.length
  let y := enter sp (slide + 0x100000fd0) len g
  have l : Layout (y 31) v b := h.layout
  have width : len.toNat = rs.length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have range : validRange (shape rs.length) (y 2) (y 3) := by
    change validRange (shape rs.length) 0 len
    refine ⟨Nat.zero_le _,?_,Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [width]
    omega
  have capacity (i : Nat) (hi : i < 8) : (rs.map project).length ≤ (v i).cap := by
    rw [List.length_map,reuse.capacity i hi]
    exact fits i hi
  have input := view l rfl src capacity range
  have cols := Pusher.adapter (x := y) h.header reuse.size (l.header rfl)
  obtain ⟨out,z,ran,rep,diff,call,contract⟩ :=
    invoke l.frame cols (l.sep rfl) range input h.ledger slide unknown
  have lens : sliceLengths (y 3 - y 2) = shape rs.length := by
    change sliceLengths (len - 0) = _
    rw [show len - 0 = len from BitVec.sub_zero len]
    rfl
  have selected : selection (rs.map project) (y 2) (y 3) = rs.map project := by
    change ((rs.map project).drop 0).take (len.toNat - 0) = _
    rw [width,Nat.sub_zero,List.drop_zero,List.take_of_length_le (by simp)]
  rw [lens,selected] at call contract
  obtain ⟨state,kept,full⟩ := preserved h rep diff
  refine ⟨out,z,?_,state,call,contract,kept,full⟩
  exact returned load ran contract.bounds.1

#print axioms preserved
#print axioms bytes
#print axioms returned
#print axioms issued
end NiuePay.A64.Deferred.Capture.Projection.Bridge
