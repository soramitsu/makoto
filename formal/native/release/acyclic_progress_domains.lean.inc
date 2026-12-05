namespace Norito.Release.AcyclicDomains
open Norito.Native.Flow
open Norito.Release.Bounds

structure Witness where
  size : BitVec 64
  first : BitVec 64
  last : BitVec 64
  mode : BitVec 64
  bytes : BitVec 64 → BitVec 8
  choices : Nat → Nat → Bool
  clobbers : Nat → BitVec 64
  scalarChoices : Nat → Bool

def canonical (x : BitVec 64) : Bool :=
  x.setWidth 32 == (x.setWidth 1).setWidth 32

-- Match the disjunction of the independent scalar proof without losing the
-- instruction count attached to each bit-vector path guard.
inductive Paths where
  | leaf (enabled : Bool) (cost : Nat)
  | either (a b : Paths)

def Paths.within (max : Nat) : Paths → Bool
  | .leaf guard cost => guard && decide (cost ≤ max)
  | .either a b => a.within max || b.within max

def Paths.has (cost : Nat) : Paths → Prop
  | .leaf guard n => guard = true ∧ cost = n
  | .either a b => a.has cost ∨ b.has cost

theorem Paths.select (p : Paths) (budget : Nat) (h : p.within budget = true) :
    ∃ cost, p.has cost ∧ cost ≤ budget := by
  induction p with
  | leaf g n =>
    simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨n, ⟨h.1,rfl⟩,h.2⟩
  | either a b ia ib =>
    rcases Bool.or_eq_true_iff.mp h with l|r
    · obtain ⟨n,act,bnd⟩ := ia l
      exact ⟨n,Or.inl act,bnd⟩
    · obtain ⟨n,act,bnd⟩ := ib r
      exact ⟨n,Or.inr act,bnd⟩

-- Only the low 32 bits of the mode register enter the ABI premise. A64
-- register writes outside this projection are unconstrained. A returning BL
-- obeys the platform's callee-save rule.
inductive Effect where
  | value (n : Nat) | cset | copy (r : Nat) | havoc
  deriving Inhabited, DecidableEq

def effect (w r : Nat) : Effect := Id.run do
  let d := w % 32
  let keep := Effect.copy r
  if w &&& 0xffe00fe0 == 0x1a8007e0 && bits w 16 5 == 31 then
    return if d = r then .cset else keep  -- CSINC Wd,WZR,WZR,cond
  if w &&& 0xffe00000 == 0x52800000 then
    return if d = r then .value (bits w 5 16) else keep
  if w &&& 0xffe0ffe0 == 0xaa0003e0 then
    return if d = r then .copy (bits w 16 5) else keep
  if w >>> 26 == 37 then return if 19 ≤ r && r ≤ 29 then keep else .havoc
  if w &&& 0xff000010 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 then return keep
  if [0x91000000,0xd1000000].contains (w &&& 0xffc00000) ||
     [0x8b000000,0xcb000000,0xeb000000].contains (w &&& 0xffe0fc00) ||
     w &&& 0xffc00000 == 0x39400000 then
    return if d = r then .havoc else keep
  if w &&& 0xffc00000 == 0xa9400000 then -- LDP X, X, signed offset, no writeback
    return if d = r || bits w 10 5 == r then .havoc else keep
  if w &&& 0xffc00000 == 0xa9000000 then return keep -- STP X, X, signed offset
  return .havoc

abbrev Regs := Nat → BitVec 64

def permits (old new : Regs) (r : Nat) : Effect → Prop
  | .value n => (new r).setWidth 32 = BitVec.ofNat 32 n
  | .cset => (new r).setWidth 32 = 0 ∨ (new r).setWidth 32 = 1
  | .copy src => (new r).setWidth 32 = (old src).setWidth 32
  | .havoc => True

def enough (src : List Nat) : Effect → Bool
  | .value n => n = 0 || n = 1
  | .cset => true
  | .copy r => src.contains r
  | .havoc => false

private theorem transfer {rs : List Nat} {e : Effect} {r : Nat} {old new : Regs}
    (supply : ∀ n ∈ rs, canonical (old n) = true)
    (h : enough rs e = true) (step : permits old new r e) : canonical (new r) = true := by
  have depends (x : BitVec 64) : canonical x =
      (x.setWidth 32 == ((x.setWidth 32).setWidth 1).setWidth 32) := by
    unfold canonical
    rw [BitVec.setWidth_setWidth_of_le x (by decide : 1 ≤ 32)]
  cases e with
  | value n =>
    simp [enough] at h
    rcases h with rfl|rfl <;> simp only [permits] at step <;> rw [depends,step] <;> decide
  | cset =>
    rcases step with h|h <;> rw [depends,h] <;> decide
  | copy src =>
    have got := supply src (List.contains_iff_mem.mp h)
    change (new r).setWidth 32 = (old src).setWidth 32 at step
    rwa [depends,step,← depends]
  | havoc => simp [enough] at h

def nexts (e : Env) (lo hi pc w : Nat) : Option (List Nat) := do
  match ← decode e true lo hi pc w with
  | .ret | .abort => return []
  | .go d => return [d]
  | .choose a b => return [a,b]
  | .call _ _ => none

structure Body where
  start : Nat
  finish : Nat
  words : List (Nat × Nat)
  need : Nat → List Nat
  input : List Nat

def valid (env : Env) (f : Body) : Bool :=
  (f.need f.start).all (fun r => f.input.contains r) &&
  f.words.all fun (pc,w) => match nexts env f.start f.finish pc w with
    | none => false
    | some qs => qs.all fun q => (f.need q).all fun r => enough (f.need pc) (effect w r)

inductive Reached (env : Env) (f : Body) : Nat → Regs → Prop
  | entry (regs) (typed : ∀ r ∈ f.input, canonical (regs r) = true) : Reached env f f.start regs
  | step {pc q w qs before after} (seen : Reached env f pc before) (word : (pc,w) ∈ f.words)
      (control : nexts env f.start f.finish pc w = some qs) (ed : q ∈ qs)
      (registers : ∀ r, permits before after r (effect w r)) : Reached env f q after

theorem reachedFacts {e f pc regs} (check : valid e f = true) (h : Reached e f pc regs) :
    ∀ r ∈ f.need pc, canonical (regs r) = true := by
  obtain ⟨initial,all⟩ := Bool.and_eq_true_iff.mp check
  induction h with
  | entry rs typed =>
    intro r mem
    exact typed r (List.contains_iff_mem.mp (List.all_eq_true.mp initial r mem))
  | @step pc q w qs before after seen word control ed registers ih =>
    have supported := List.all_eq_true.mp all (pc,w) word
    simp only [control, List.all_eq_true] at supported
    intro r mem
    exact transfer ih (supported q ed r mem) (registers r)
