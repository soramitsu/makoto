import Std

/-! Projection of normal A64 steps onto the intra-procedure PC and stack depth.
A returning call obeys the Apple arm64 ABI. Exceptions, loaded values, LR
integrity and memory contents are outside this projection. The loader resolves
the imports in the immutable image manifest. -/
namespace Norito.Native.Flow

structure Env where
  entries : Array Nat
  imports : Array Nat
  noreturns : Array Nat
  probes : Array Nat
  deriving Repr

structure Point where
  pc : Nat
  depth : Nat
  deriving Repr, DecidableEq

inductive Event
  | localStep (next : Point)
  | ret (depth : Nat)
  | tailCall (target depth : Nat)
  | stop
  deriving Repr, DecidableEq

def bits (w start width : Nat) := (w >>> start) % (2^width)
def signed (v width : Nat) : Int :=
  if v < 2^(width-1) then v else (v : Int) - (2^width : Nat)

def target (pc imm width : Nat) : Option Nat :=
  let a := (pc : Int) + 4*signed imm width
  if a < 0 then none else some a.toNat

/-- Amount subtracted from SP by an ordinary, non-control instruction. A64's
GPR register 31 denotes SP only for specific operand classes. Unsupported
SP destinations, system instructions and instruction classes fail closed. -/
def stackEffect (w : Nat) : Option Int := Id.run do
  let group := bits w 25 4
  let rd := bits w 0 5
  let rn := bits w 5 5
  if group == 7 || group == 15 then return some 0  -- SIMD / FP
  if group == 5 || group == 13 then                -- data processing, register
    if w &&& 0x1fe00000 == 0x0b200000 && rd == 31 && bits w 29 1 == 0 then return none
    return some 0
  if group == 8 || group == 9 then                 -- data processing, immediate
    let op := w &&& 0x1f800000
    if op == 0x11000000 then
      if rd != 31 || bits w 29 1 == 1 then return some 0
      if rn != 31 then return none
      let amount : Int := bits w 10 12 * (if bits w 22 1 == 1 then 4096 else 1)
      return some (if bits w 30 1 == 1 then amount else -amount)
    if op == 0x12000000 then
      if rd == 31 && bits w 29 2 != 3 then return none
      return some 0
    if w &&& 0x1f000000 == 0x10000000 || [0x12800000,0x13000000,0x13800000].contains op then
      return some 0
    return none
  if [4,6,12,14].contains group then               -- loads and stores
    if rn != 31 then return some 0
    if w &&& 0x3a000000 == 0x28000000 then        -- pair
      let mode := bits w 23 2
      if mode == 1 || mode == 3 then
        let scale := 2 + (if bits w 26 1 == 1 then bits w 30 2 else bits w 31 1)
        return some (-(signed (bits w 15 7) 7 * (2^scale : Nat)))
      return some 0
    let op := w &&& 0x3b000000
    if op == 0x39000000 || op == 0x18000000 then return some 0
    if op == 0x38000000 then
      let mode := bits w 10 2
      if bits w 21 1 == 1 then return (if mode == 2 then some 0 else none)
      if mode == 1 || mode == 3 then return some (-signed (bits w 12 9) 9)
      return some 0
  return none

def eval (env : Env) (lo hi w : Nat) (q : Point) : Option (List Event) := do
  let p := q.pc
  let d := q.depth
  let next := Event.localStep ⟨p+4,d⟩
  if w == 0xd65f03c0 then return [.ret d]
  if w == 0xd63f0200 then
    guard (env.probes.contains p)
    return [next]
  if w &&& 0x7c000000 == 0x14000000 then
    let dst ← target p (bits w 0 26) 26
    if bits w 31 1 == 1 then
      guard (env.entries.contains dst || env.imports.contains dst)
      return (if env.noreturns.contains dst then [.stop] else [next])
    return (if lo ≤ dst && dst < hi then [.localStep ⟨dst,d⟩] else [.tailCall dst d])
  if w &&& 0xff000010 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 ||
     w &&& 0x7e000000 == 0x36000000 then
    let width := if w &&& 0x7e000000 == 0x36000000 then 14 else 19
    let dst ← target p (bits w 5 width) width
    return [.localStep ⟨dst,d⟩, next]
  let delta ← stackEffect w
  let d' := (d : Int)+delta
  guard (0 ≤ d')
  return [.localStep ⟨p+4,d'.toNat⟩]

structure Routine where
  start : Nat
  finish : Nat
  /-- The final linked image as (PC, instruction word) pairs, in address order. -/
  code : List (Nat × Nat)
  /-- A piecewise constant candidate invariant submitted by the producer. -/
  depth : Nat → Nat

def admits (f : Routine) (q : Point) : Bool :=
  f.start ≤ q.pc && q.pc < f.finish && q.pc % 4 == 0 &&
  f.depth q.pc == q.depth && q.depth % 16 == 0

def accepts (env : Env) (f : Routine) : Event → Bool
  | .localStep n => admits f n
  | .ret d => d == 0
  | .tailCall dst d => d == 0 && env.entries.contains dst
  | .stop => true

def checkWord (env : Env) (f : Routine) (p : Nat × Nat) : Bool :=
  let q : Point := ⟨p.1, f.depth p.1⟩
  admits f q &&
  match eval env f.start f.finish p.2 q with
  | some es => es.all (accepts env f)
  | none => false

def consecutive : Nat → Nat → List (Nat × Nat) → Bool
  | pc, endPc, [] => pc == endPc
  | pc, endPc, x :: xs => pc == x.1 && consecutive (pc+4) endPc xs

def check (env : Env) (f : Routine) : Bool :=
  consecutive f.start f.finish f.code && admits f ⟨f.start,0⟩ &&
  f.code.all (checkWord env f)

/-- Normal branches admit either flag outcome. PC and instruction word must
be a pair from the final linked function. -/
inductive Step (env : Env) (f : Routine) : Point → Event → Prop
  | exec {p w d es e} (word : (p,w) ∈ f.code)
      (decoded : eval env f.start f.finish w ⟨p,d⟩ = some es)
      (edge : e ∈ es) : Step env f ⟨p,d⟩ e

theorem preserves {env : Env} {f : Routine} (ok : check env f = true)
    {q e} (valid : admits f q = true) (step : Step env f q e) : accepts env f e = true := by
  cases step with
  | @exec p w d es e word decoded edge =>
    have depth : f.depth p = d := by
      simp [admits] at valid
      exact valid.1.2
    have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (p,w) word
    simp only [checkWord, depth, decoded, Bool.and_eq_true, List.all_eq_true] at one
    exact one.2 _ edge

inductive Reachable (env : Env) (f : Routine) : Point → Prop
  | entry : Reachable env f ⟨f.start,0⟩
  | next {q q'} : Reachable env f q → Step env f q (.localStep q') → Reachable env f q'

theorem reachable_admitted {env : Env} {f : Routine} (ok : check env f = true)
    {q} (reach : Reachable env f q) : admits f q = true := by
  induction reach with
  | entry => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  | next _ step ih => exact preserves ok ih step

theorem return_restores_stack {env : Env} {f : Routine} (ok : check env f = true)
    {q d} (reach : Reachable env f q) (ret : Step env f q (.ret d)) : d = 0 :=
  eq_of_beq (preserves ok (reachable_admitted ok reach) ret)

/-- A direct internal BL or a tail B into another routine. Local jumps and
import stubs use the separately checked control-flow and runtime contracts. -/
def internalTarget (env : Env) (f : Routine) (pc w : Nat) : Option Nat := do
  guard (w &&& 0x7c000000 == 0x14000000)
  let dst ← target pc (bits w 0 26) 26
  guard (bits w 31 1 == 1 || dst < f.start || f.finish ≤ dst)
  guard (env.entries.contains dst)
  return dst

def boundedWord (env : Env) (budget rank : Nat → Nat) (f : Routine) (pw : Nat × Nat) : Bool :=
  let depth :=  f.depth pw.1
  decide (depth ≤ budget f.start) &&
    match internalTarget env f pw.1 pw.2 with
    | none => true
    | some dst => decide (depth + budget dst ≤ budget f.start ∧ rank dst < rank f.start)

/-- An internal call stack ending at a program counter. Its total consumption
includes the local depth at each active call. Imported routines use their own
Darwin stack contract. -/
inductive InternalStack (env : Env) (owns : Routine → Prop) : Nat → Nat → Nat → Prop
  | leaf {f pc w} : owns f → (pc,w) ∈ f.code →
      InternalStack env owns f.start (f.depth pc) 0
  | push {f pc w dst used nesting} : owns f → (pc,w) ∈ f.code →
      internalTarget env f pc w = some dst → InternalStack env owns dst used nesting →
      InternalStack env owns f.start (f.depth pc + used) (nesting+1)

theorem stackBound {env : Env} {owns : Routine → Prop} {budget rank : Nat → Nat}
    (cert : ∀ f, owns f → f.code.all (boundedWord env budget rank f) = true)
    {entry bytes nesting} (stack : InternalStack env owns entry bytes nesting) :
    bytes ≤ budget entry ∧ nesting ≤ rank entry := by
  induction stack with
  | leaf own word =>
    have h := (List.all_eq_true.mp (cert _ own)) _ word
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, Nat.zero_le _⟩
  | push own word edge _ ih =>
    have h := (List.all_eq_true.mp (cert _ own)) _ word
    simp only [boundedWord, edge, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

end Norito.Native.Flow
