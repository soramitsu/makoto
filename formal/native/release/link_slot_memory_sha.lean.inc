import StoreEffects
import FixedRounds

namespace Norito.Release.ShaSlot
open Norito.Native.Flow
open Norito.Release.StoreEffects

inductive Value where
  | unknown | number (n : Nat) | stack (off : Int) | state (off : Int)
  deriving DecidableEq, Repr, Inhabited

/-- Values carried by data words may be arbitrary. Only exact integers may select a
    control edge or index a store. Stack and state pointers keep their separate origins. -/
def add : Value → Int → Value
  | .unknown, _ => .unknown
  | .number n, i => .number ((n+i) % (2^64 : Int)).toNat
  | .stack off, i => .stack (off+i)
  | .state off, i => .state (off+i)

inductive Change where
  | forget (rs : List Nat)
  | constant (rd value : Nat)
  | plus (rd rn : Nat) (k : Int)
  | stackPair (delta : Int) (load : Bool)
  | sum (rd rn rm : Nat)
  | aligned (rd rn : Nat)
  deriving Inhabited, DecidableEq

structure Op where
  change : Change
  control : Norito.Native.FixedRounds.Op
  store : Option Store
  deriving DecidableEq

def decodeChange (w : Nat) (action : Norito.Native.FixedRounds.Op) (st : Option Store) : Option Change := do
  let rd := bits w 0 5
  let rn := bits w 5 5
  let rm := bits w 16 5
  if w &&& 0x3a000000 == 0x28000000 then
    let mode := bits w 23 2
    if mode != 2 then
      guard (rn == 31 && bits w 26 1 == 0 && bits w 30 2 == 2)
      -- A pre-index pair saves X28/X27, a post-index pair restores them.
      guard (rd == 28 && bits w 10 5 == 27)
      return Change.stackPair (8 * signed (bits w 15 7) 7) (bits w 22 1 == 1)
    return .forget (if bits w 22 1 == 1 && bits w 26 1 == 0 then [rd,bits w 10 5] else [])
  if [0x91000000,0xd1000000].contains (w &&& 0xffc00000) then
    let k : Int := bits w 10 12
    return .plus rd rn (if bits w 30 1 == 1 then -k else k)
  if w &&& 0xffe0fc00 == 0x8b000000 then return .sum rd rn rm
  if w == 0x927df10a then return .aligned 10 8
  if [0xd2800000,0x52800000].contains (w &&& 0xffe00000) then
    return .constant rd (bits w 5 16)
  if w == 0x6f00e400 || st.isSome then return .forget []
  match action with
  | .cmp .. | .bne .. | .ret => return .forget []
  | _ =>
    guard (rd != 31)
    return .forget [rd]

def decodeOp (pc w : Nat) : Option Op := do
  let action ← Norito.Native.FixedRounds.decode pc w
  let st ← decode w
  let change ← decodeChange w action st
  return ⟨change,action,st⟩

def initial : Array Value :=
  ((Array.replicate 32 Value.unknown).set! 0 (.state 0)).set! 31 (.stack 0)

def step (c : Change) (r : Array Value) : Array Value :=
  match c with
  | .forget rs => rs.foldl (fun a d => a.set! d .unknown) r
  | .constant rd n => r.set! rd (.number n)
  | .plus rd rn k => r.set! rd (add r[rn]! k)
  | .stackPair delta load =>
    let a := r.set! 31 (add r[31]! delta)
    if load then (a.set! 28 .unknown).set! 27 .unknown else a
  | .sum rd rn rm => r.set! rd (match r[rm]! with
      | .number n => add r[rn]! n | _ => .unknown)
  | .aligned rd rn => r.set! rd (match r[rn]! with
      | .number n => .number ((BitVec.ofNat 64 n &&& 0xfffffffffffffff8).toNat) | _ => .unknown)

def location (s : Store) (r : Array Value) : Value :=
  match s.offset with
  | .imm off => add r[s.base]! off
  | .reg rm 3 1 => match (if rm = 31 then .number 0 else r[rm]!) with
    | .number n => add r[s.base]! n | _ => .unknown
  | _ => .unknown

/-- Bytes reserved by the linked compressors on the normal Darwin stack. -/
def frameBytes (len : Nat) : Nat := if len = 32 then 320 else 704

def fits (len : Nat) (regs : Array Value) (s : Store) : Bool :=
  match location s regs with
  | .stack i =>
    match regs[31]! with
    | .stack sp =>
      -- A predecrement pair allocates its own stack interval as it writes it.
      let lower := min sp (sp + if s.base == 31 then s.writeback.getD 0 else 0)
      decide (lower ≤ i ∧ -(frameBytes len : Int) ≤ i ∧ i + s.width ≤ 0)
    | _ => false
  | .state i => decide (0 ≤ i ∧ i + s.width ≤ len)
  | _ => false

structure State where
  pc : Nat
  regs : Array Value
  counters : Norito.Native.FixedRounds.Abs
  deriving DecidableEq

def entry : State := ⟨0,initial,⟨none,none,none⟩⟩

def next (o : Op) (a : State) : Option State := do
  let (p,c) ← Norito.Native.FixedRounds.absStep o.control a.pc a.counters
  return ⟨p,step o.change a.regs,c⟩

def check (prog : Array Op) (len : Nat) : Nat → State → Bool
  | 0, _ => false
  | k+1, s => Id.run do
    let some op := prog[s.pc]? | return false
    if !(op.store.all (fits len s.regs)) then return false
    if op.control == .ret then return k == 0
    let some s' := next op s | return false
    return check prog len k s'

inductive Reaches (prog : Array Op) (start : State) : State → Prop where
  | first : Reaches prog start start
  | advance {s t o} : Reaches prog start s → prog[s.pc]? = some o →
      next o s = some t → Reaches prog start t

theorem current {prog len fuel s o} (ok : check prog len fuel s = true)
    (fetched : prog[s.pc]? = some o) : o.store.all (fits len s.regs) = true := by
  cases fuel with
  | zero => simp [check] at ok
  | succ k =>
    cases h : o.store.all (fits len s.regs) <;> simp_all [check]

theorem allSteps {prog len fuel start s} (ok : check prog len fuel start = true)
    (reachable : Reaches prog start s) : ∃ k, check prog len k s = true := by
  induction reachable with
  | first => exact ⟨_,ok⟩
  | @advance p t o _ fetched advanced ih =>
    obtain ⟨k,pass⟩ := ih
    cases k with
    | zero => simp [check] at pass
    | succ k =>
      have valid := current pass fetched
      by_cases ret : o.control = .ret
      · simp [next,ret,Norito.Native.FixedRounds.absStep] at advanced
      · exact ⟨k,by simpa [check,fetched,valid,ret,advanced] using pass⟩

/-- A concrete machine store at the certified effective address preserves every
    caller spill byte for any stack and writable state placements satisfying the ABI. -/
theorem savedBytes {len regs s} (safe : fits len regs s = true)
    (state stack top : Nat) (stackBelow : stack ≤ top-8) (stateMapped : state+len ≤ 2^64)
    (separate : state+len ≤ top-8 ∨ top ≤ state)
    (actual : Nat → W) (vec : Nat → BitVec 128) (sp : W) (mem : Guards.Memory)
    (addressOrigin : match location s regs with
       | .stack i => ((address s actual sp).toNat : Int) = stack+i
       | .state i => ((address s actual sp).toNat : Int) = state+i
       | _ => False)
    (stackMapped : stack ≤ 2^64) (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) :
    execute s actual vec sp mem p = mem p := by
  apply outside
  all_goals
    cases h : location s regs <;> simp [fits,h] at safe addressOrigin
    · split at safe <;> simp_all <;> omega
    · omega
end Norito.Release.ShaSlot
