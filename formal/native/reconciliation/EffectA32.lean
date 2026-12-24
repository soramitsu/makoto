import EffectA32Words
import OrderedSites

/-!
The pre-state contains the visible A32 registers. The bank selector and
upper halves of their backing 64-bit registers live outside this model.
Transfers name the PC helper and its argument. For exception return the
environment supplies the pending-exception bit after the request.
-/
namespace NiuePay.EffectA32
open OperandMachine
set_option autoImplicit false
noncomputable section

inductive Slot where
  | integer (bound : Nat)
  | flag
  | bits (width : Nat)
  | kind

def readSlot : Slot → Scalar.Arg → Option Nat
  | .integer bound, .number x => if 0 ≤ x ∧ x ≤ bound then some x.toNat else none
  | .flag, .boolVal x => some (bit x)
  | .bits w, .word n x => if w = n ∧ x < 2^w then some x else none
  | .kind, .tag "SRType" k => if k < 5 then some k else none
  | _,_ => none

def bindSlots : List Slot → List Scalar.Arg → Option (List Nat)
  | [], [] => some []
  | p::ps, x::xs => do return (← readSlot p x) :: (← bindSlots ps xs)
  | _,_ => none

theorem arity (slots : List Slot) (vs : List Scalar.Arg) (ns : List Nat)
    (ok : bindSlots slots vs = some ns) :
    slots.length = vs.length ∧ ns.length = vs.length := by
  induction slots generalizing vs ns with
  | nil => cases vs <;> simp_all [bindSlots]
  | cons p ps ih =>
    cases vs with
    | nil => simp [bindSlots] at ok
    | cons x xs =>
      simp only [bindSlots] at ok
      cases h : readSlot p x <;> cases t : bindSlots ps xs <;> simp [h,t] at ok
      subst ns
      simp [ih xs _ t]

structure Input where
  r : Registers
  pc : BitVec 32
  regs : Nat → BitVec 32
  exceptional : Bool

def readReg (i : Input) (n : Nat) : BitVec 32 :=
  if n = 15 then i.pc + (if i.r.t then 4 else 8) else i.regs n

inductive Expr where
  | lit (n : Nat)
  | arg (position : Nat)
  | carry | pending
  | reg (index : Expr)
  | shift (flag : Bool) (x kind amount ci : Expr)
  | adc (flags : Bool) (x y ci : Expr)
  | logic (op : Logic) (x y : Expr)
  | slice (lo width : Nat) (x : Expr)
  | signed (width : Nat) (x : Expr)
  | pack (width : Nat) (hi lo : Expr)
  | mul (x y : Expr)
  | plus (x y : Expr)
  | equal (x y : Expr)
  | zero (x : Expr)

def value (a : Algebra) (i : Input) (args : List Nat) : Expr → Int
  | .lit n => n
  | .arg pos => args[pos]?.getD 0
  | .carry => bit i.r.carry
  | .pending => bit i.exceptional
  | .reg n => (readReg i (value a i args n).toNat).toNat
  | .shift flag x t n c =>
    let pair := rotate a (value a i args x).toNat (value a i args t).toNat
      (value a i args n).toNat (value a i args c).toNat
    if flag then pair.2 else pair.1
  | .adc flags x y c =>
    let pair := a.add (value a i args x).toNat (value a i args y).toNat
      (value a i args c).toNat
    if flags then pair.2 else pair.1
  | .logic op x y => (a.logic op (value a i args x).toNat (value a i args y).toNat).toNat
  | .slice lo w x => a.slice lo w (value a i args x)
  | .signed w x => a.sign w (value a i args x).toNat
  | .pack w x y => value a i args x * 2^w + value a i args y
  | .mul x y => value a i args x * value a i args y
  | .plus x y => value a i args x + value a i args y
  | .equal x y => bit (value a i args x == value a i args y)
  | .zero x => bit (value a i args x == 0)

inductive Event (α : Type) where
  | get (n : α)
  | getC
  | request (x kind amount ci : α)
  | sum (x y ci : α)
  | put (n v : α)
  | flag (index : Nat) (v : α)
  | pc (v : α)
  | exception (v : α)

inductive Tree where
  | branch (condition : Expr) (yes no : Tree)
  | finish (effects : List (Event Expr))

def observe (f : Expr → Nat) : Event Expr → Event Nat
  | .get n => .get (f n)
  | .getC => .getC
  | .request x t n c => .request (f x) (f t) (f n) (f c)
  | .sum x y c => .sum (f x) (f y) (f c)
  | .put n v => .put (f n) (f v)
  | .flag n v => .flag n (f v)
  | .pc v => .pc (f v)
  | .exception v => .exception (f v)

def trace (f : Expr → Nat) : Tree → List (Event Nat)
  | .finish es => es.map (observe f)
  | .branch p yes no => if f p == 1 then trace f yes else trace f no

def valid (a : Algebra) : Event Nat → Bool
  | .get n => decide (n ≤ 15)
  | .request _ t n _ => entry a t n != 0
  | .put n v => decide (n < 15 ∧ v < 2^32)
  | .flag n v => decide (n < 4 ∧ v < 2)
  | .pc v | .exception v => decide (v < 2^32)
  | _ => true

structure Frame where
  regs : Nat → BitVec 32
  flags : Nat → Bool
  transfer : Option (Bool × BitVec 32)
  pending : Bool

def initial (i : Input) : Frame := ⟨i.regs,i.r.flags.nzcv.val.testBit,none,false⟩

def applyEvent (i : Input) (s : Frame) : Event Nat → Frame
  | .put n v => {s with regs := fun j => if j = n then BitVec.ofNat 32 v else s.regs j}
  | .flag n v => {s with flags := fun j => if j = n then v == 1 else s.flags j}
  | .pc v => {s with transfer := some (false,BitVec.ofNat 32 v)}
  | .exception v => {s with transfer := some (true,BitVec.ofNat 32 v), pending := i.exceptional}
  | _ => s

def run (a : Algebra) (i : Input) (slots : List Slot) (vs : List Scalar.Arg) (p : Tree) :
    Option (List (Event Nat) × Frame) := do
  let args ← bindSlots slots vs
  let es := trace (fun x => (value a i args x).toNat) p
  guard (es.all (valid a))
  return (es, es.foldl (applyEvent i) (initial i))

theorem same (s c : List Nat) (wiring : c = s) (x y : Tree) (paired : y = x)
    (i : Input) (slots : List Slot) (vs : List Scalar.Arg) :
    run (fromC c) i slots vs y = run (fromSail s) i slots vs x := by
  rw [operations s c wiring,paired]

theorem safe (a : Algebra) (i : Input) (slots : List Slot) (vs : List Scalar.Arg) (p : Tree)
    (es : List (Event Nat)) (after : Frame) (ok : run a i slots vs p = some (es,after)) :
    slots.length = vs.length ∧ (∀ e ∈ es, valid a e = true) ∧
    after = es.foldl (applyEvent i) (initial i) := by
  unfold run at ok
  cases h : bindSlots slots vs with
  | none => simp [h] at ok
  | some ns =>
    simp [h,guard] at ok
    split at ok
    case isFalse => contradiction
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨(arity _ _ _ h).1,by assumption,rfl⟩

structure Ticket where
  ordinal : Nat
  decoder : String
  target : String
  program : Fin 4817
  slots : List Slot
  source : Tree
  generated : Tree

def Ticket.site (t : Ticket) : OperandSites.Site := ⟨true,t.program⟩

/-- A successful transfer into the handler supplies exactly the same
    argument vector on the two paths, in the same NZCV environment.
    Failure to bind a tag or width, an invalid shift, and register writes
    to r15 return none and never count as a successful execution. -/
def handler (a : Algebra) (i : Input) (t : Ticket) (ok : OperandSites.atCall t.site i.r)
    (c : Bool) : Option (List (Event Nat) × Frame) := do
  match ← OperandSites.evaluate t.site i.r ok c with
  | .skip => return ([],initial i)
  | .invoke vs => run a i t.slots vs (if c then t.generated else t.source)

theorem compose (s c : List Nat) (wiring : c = s) (t : Ticket)
    (paired : t.generated = t.source) (i : Input) (ok : OperandSites.atCall t.site i.r) :
    handler (fromC c) i t ok true = handler (fromSail s) i t ok false := by
  obtain ⟨out,h⟩ := OperandSites.both _ _ ok
  rw [handler,handler,h true,h false,operations s c wiring,paired]
  cases out <;> rfl

theorem taken (s : List Nat) (t : Ticket) (i : Input) (ok : OperandSites.atCall t.site i.r)
    (yes : EntryCondition.holds i.r.flags = true) :
    ∃ vs, (∀ c, OperandSites.evaluate t.site i.r ok c = some (.invoke vs)) ∧
      handler (fromSail s) i t ok false = run (fromSail s) i t.slots vs t.source := by
  obtain ⟨vs,_,h⟩ := (OperandSites.reached t.site i.r ok yes).1
  exact ⟨vs,h,by rw [handler,h false]; rfl⟩

#print axioms arity
#print axioms same
#print axioms safe
#print axioms compose
#print axioms taken
end
end NiuePay.EffectA32
