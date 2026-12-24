import TrajectoryMachine

/-! A single byte-addressed memory for fetches, loads and stores. The flat
step takes neither a code table nor a step index. In particular, stores
are unrestricted here. Successful simulation must justify the separation
of instructions, mutable regions and read-only inputs. -/
namespace NiuePay.Trajectory.Flat
open RetailDecode (Registers Memory Effect Transfer execute updated)
open SailEntry (destination)
open RetailTraceData (pages)
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

structure State where
  pc : Nat
  regs : Reg
  bytes : Memory

def fetch (bytes : Memory) (pc : Nat) : Option Nat := do
  let a ← bytes pc
  let b ← bytes (pc+1)
  let c ← bytes (pc+2)
  let d ← bytes (pc+3)
  return a + 256*b + 65536*c + 16777216*d

def store (bytes : Memory) (t : Transfer) : Memory := fun a =>
  if t.address ≤ a ∧ a < t.address+t.bytes then some (octet t.value (a-t.address))
  else bytes a

def commit (s : State) (e : Effect) : State :=
  let bytes := match e.data with
    | none => s.bytes
    | some t => if t.store then store s.bytes t else s.bytes
  ⟨e.next,flatten (updated e.writes (inflate s.regs)),bytes⟩

def step (origin : Dispatch.Origin) (s : State) : Option State := do
  let word ← fetch s.bytes s.pc
  let e ← Dispatch.decode origin (inflate s.regs) s.bytes s.pc word
  return commit s e

def advance (origin : Dispatch.Origin) : Nat → State → Option State :=
  Nat.rec some (fun _ rest s => (step origin s).bind rest)

def reserved (a : Nat) :=
  (base ≤ a ∧ a < base+4096) ∨ (destination ≤ a ∧ a < destination+96)

def initial (img : Image) (extra : Memory) : Memory := fun a =>
  if a < 0x200000000 then
    if RetailTrace.present pages a then some (RetailTrace.byte pages a) else extra a
  else if a < base then (memory img 0 a).or (extra a)
  else (SailEntry.data SailPiece00.pointer SailPiece00.header 0 a).or (extra a)

def bytes (fixed : Memory) (s : Machine) : Memory := fun a =>
  if base ≤ a ∧ a < base+4096 then some (octet s.1.stack (a-base))
  else if destination ≤ a ∧ a < destination+96 then some (octet s.2 (a-destination))
  else fixed a

def layout (img : Image) (extra : Memory) (s : Machine) : State :=
  ⟨s.1.pc,s.1.regs,bytes (initial img extra) s⟩

def Extends (m n : Memory) := ∀ a v, m a = some v → n a = some v

variable {img : Image} {extra : Memory} {s t : Machine}

theorem caller (img : Image) (extra : Memory) (s : Machine) :
    Extends (SailEntry.data SailPiece00.pointer SailPiece00.header s.1.stack)
      (layout img extra s).bytes := by
  intro a v h
  simp only [SailEntry.data,SailEntry.base,SailEntry.octet] at h
  simp only [layout,bytes,base,destination,initial,SailEntry.data,SailEntry.base,SailEntry.octet]
  split at h
  · rw [if_pos (by omega)]; exact h
  rw [if_neg (by omega)]
  split at h
  · repeat' first | rw [if_neg (by omega)] | rw [if_pos (by omega)]
    rw [h]; rfl
  split at h
  · repeat' first | rw [if_neg (by omega)] | rw [if_pos (by omega)]
    rw [h]; rfl
  contradiction

theorem vector (img : Image) (extra : Memory) (s : Machine) :
    Extends (memory img s.1.stack) (layout img extra s).bytes := by
  intro a v h
  simp only [layout,bytes,base,destination,initial]
  by_cases hi : 0x30ffff000 ≤ a
  · simp only [memory,base,hi,if_true] at h
    split at h
    · rw [if_pos (by omega)]; exact h
    contradiction
  rw [if_neg (by omega),if_neg (by omega)]
  by_cases lo : a < 0x200000000
  · simp only [memory,base] at h
    repeat' first | rw [if_neg (by omega)] at h | rw [if_pos (by omega)] at h
    rw [col, if_neg (by omega)] at h
    contradiction
  have eq : memory img 0 a = memory img s.1.stack a := by
    simp only [memory,base,hi,if_false]
  rw [if_neg lo,if_pos (by omega),eq,h]; rfl

theorem fetched (ok : SailPath.located s.1.pc = true) :
    fetch (layout img extra s).bytes s.1.pc =
      some (RetailTrace.word pages s.1.pc) := by
  have lower : HiddenRegisters.sites.all (fun x => decide (x.1+3 < 0x200000000)) = true :=
    by decide +kernel
  have site := Dispatch.loaded ok
  have small := of_decide_eq_true (List.all_eq_true.mp lower _ site)
  have page := List.all_eq_true.mp RetailFetch.words _ site
  simp only [RetailTrace.matchesSite,Bool.and_eq_true] at page
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,_⟩ := page
  have one (a : Nat) (lo : a < 0x200000000) (hit : RetailTrace.present pages a = true) :
      (layout img extra s).bytes a = some (RetailTrace.byte pages a) := by
    simp only [layout,bytes,initial,base,destination]
    rw [if_neg (by omega),if_neg (by omega),if_pos lo,if_pos hit]
  simp only [fetch,one _ (by omega) h0,one _ (by omega) h1,one _ (by omega) h2,
    one _ small h3,Option.pure_def,bind,Option.bind_some]
  rfl

theorem extendedLoad {m n : Memory} (ok : Extends m n) (a k v : Nat)
    (h : loads m a k = some v) : loads n a k = some v := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    simp only [loads,List.range_succ,List.foldlM_append] at h ⊢
    obtain ⟨z,pref,last⟩ := Option.bind_eq_some_iff.mp h
    have eq := ih z pref
    simp only [loads] at eq
    rw [eq]
    cases rd : m (a+k) with
    | none => simp [rd] at last
    | some b =>
      simp only [List.foldlM_cons,rd,ok _ _ rd,bind,Option.bind_some] at last ⊢
      exact last

private theorem transport {α β : Type} {a b : Option α} {k : α → Option β} {v : β}
    (h : a.bind k = some v) (le : ∀ x, a = some x → b = some x) :
    b.bind k = some v := by
  obtain ⟨x,e,f⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨x,le x e,f⟩

private def Refines {α : Type} (x y : Option α) : Prop := ∀ v, x = some v → y = some v

private theorem sameBind {α β : Type} {a : Option α} {k l : α → Option β}
    (le : ∀ x, Refines (k x) (l x)) : Refines (a.bind k) (a.bind l) := by
  intro v h
  obtain ⟨x,e,f⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨x,e,le x v f⟩

private theorem sameIf {α : Type} {a b c d : Option α} {p : Prop} [Decidable p]
    (yes : Refines a c) (no : Refines b d) :
    Refines (if p then a else b) (if p then c else d) := by
  split <;> assumption

private theorem sameRest {α β : Type} {a b : Option α} {k : α → Option β}
    (le : Refines a b) : Refines (a.bind k) (b.bind k) :=
  fun _ h => transport h le

private theorem same (x : Option Effect) : Refines x x := fun _ h => h

theorem extendedTransfer {m n : Memory} (ok : Extends m n) {r : Registers} {pc w : Nat}
    {e : Effect} (h : RetailDecode.transfer r m pc w = some e) :
    RetailDecode.transfer r n pc w = some e := by
  suffices rel : Refines (RetailDecode.transfer r m pc w) (RetailDecode.transfer r n pc w) from rel e h
  simp only [RetailDecode.transfer,bind]
  repeat' first
    | apply same
    | apply sameIf
    | (apply sameRest; exact extendedLoad ok _ _)
    | (apply sameBind; intro z)

theorem extendedStep {m n : Memory} (ok : Extends m n) {r : Registers} {pc w : Nat}
    {e : Effect} (h : execute r m pc w = some e) : execute r n pc w = some e := by
  simp only [execute] at h ⊢
  split at h <;> rename_i c
  · rw [if_pos c]
    apply transport h
    exact fun _ => extendedTransfer ok
  · rw [if_neg c]; exact h

theorem written (data offset len value i : Nat) :
    octet (write data offset len value) i =
      if offset ≤ i ∧ i < offset+len then octet value (i-offset) else octet data i := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (octet (SailEntry.write data offset len value) i).testBit k = _
  split
  · simp only [octet,show 256 = 2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      SailEntry.written]
    by_cases h : k < 8
    · rw [if_pos (by omega),show 8*i+k-8*offset = 8*(i-offset)+k by omega]
    simp [h]
  · simp only [octet,show 256 = 2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      SailEntry.written]
    by_cases h : k < 8
    · rw [if_neg (by omega)]
    simp [h]

#print axioms caller
#print axioms vector
#print axioms fetched
#print axioms extendedLoad
#print axioms extendedTransfer
#print axioms extendedStep
#print axioms written
end NiuePay.Trajectory.Flat
