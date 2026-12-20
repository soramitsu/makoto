import OperationalStep
import HeapSafety
import HiddenDispatch

/-!
Operational semantics for a bounded instruction. A script is a finite
control tree of primitive instructions. Only the machine's architectural
view is available when selecting a script and its allocation table. All
later reads of memory or hidden values must go through a primitive.

The imperative interpreter and the compiler to dependency trees are
separate. A failing instruction has no successor. The event stream still
contains the successful accesses before the fault. A suspended heap
pointer carries an allocation ID as well as an owner and address.

This concerns the stated operational language. Extracting scripts,
register identities, pointer metadata and allocation tables from a
particular implementation is external to the semantics.
-/
namespace NiuePay.OperationalMachine
open SegmentReplay (Addr View Machine)
open HiddenState (Cell Store Action Code Decoder)
open OperationalStep (MemoryEvent)
open HeapSafety (Region redeem)
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Addresses in a private heap live in their own bank. No direct name
denotes a heap byte. References have to use a mediated operation. -/
inductive Root where
  | reg (index : Nat)
  | control (index : Nat)
  | physical (address : Addr)
  deriving DecidableEq

def Root.key : Root → Cell
  | .reg i => .reg i
  | .control i => .control i
  | .physical a => .physical a

structure Banks where
  reg : Nat → Nat
  control : Nat → Nat
  physical : Addr → Nat
  heap : HeapSafety.Memory

def Banks.read (x : Banks) : Root → Nat
  | .reg i => x.reg i
  | .control i => x.control i
  | .physical a => x.physical a

def Banks.write (x : Banks) (k : Root) (n : Nat) : Banks :=
  match k with
  | .reg i => {x with reg := fun j => if j = i then n else x.reg j}
  | .control i => {x with control := fun j => if j = i then n else x.control j}
  | .physical a => {x with physical := fun p => if p = a then n else x.physical p}

def Banks.poke (x : Banks) (p : Nat) (b : BitVec 8) : Banks :=
  {x with heap := fun q => if q = p then b else x.heap q}

def Banks.cells (x : Banks) : Store
  | .reg i => x.reg i
  | .control i => x.control i
  | .physical a => x.physical a
  | .privateCell i => (x.heap i).toNat

theorem get (x : Banks) (k : Root) : x.cells k.key = x.read k := by cases k <;> rfl

theorem set (x : Banks) (k : Root) (n : Nat) :
    HiddenState.update x.cells k.key [] (fun _ => n) = (x.write k n).cells := by
  funext q
  cases k <;> cases q <;> simp [HiddenState.update,Banks.write,Banks.cells,Root.key]

theorem poke (x : Banks) (p : Nat) (b : BitVec 8) :
    HiddenState.update x.cells (.privateCell p) [] (fun _ => b.toNat) = (x.poke p b).cells := by
  funext q
  cases q <;> simp [HiddenState.update,Banks.poke,Banks.cells]
  split <;> rfl

structure CPU where
  view : View
  banks : Banks

structure Slots where
  v : View
  tmp : Nat → Nat

/-- Pure arithmetic sees only registers, flags and local values. -/
structure File where
  pc : Addr
  sp : Addr
  nzcv : BitVec 4
  x : Fin 31 → BitVec 64
  q : Fin 32 → BitVec 128
  tmp : Nat → Nat

def Slots.file (s : Slots) : File := ⟨s.v.pc,s.v.sp,s.v.nzcv,s.v.x,s.v.q,s.tmp⟩
def Slots.assign (s : Slots) (f : File) : Slots :=
  ⟨⟨f.pc,f.sp,f.nzcv,f.x,f.q,s.v.mem⟩,f.tmp⟩
def Slots.temp (s : Slots) (i n : Nat) : Slots :=
  {s with tmp := fun j => if j = i then n else s.tmp j}

def Slots.memory (s : Slots) (mem : SegmentRetail.Bytes) :=
  {s with v := {s.v with mem := mem}}

structure Pointer where
  owner : Nat
  id : File → Nat
  offset : File → Nat

def Pointer.target (p : Pointer) (rs : List Region) (s : Slots) (base : Nat) :=
  redeem rs p.owner (p.id s.file) (base + p.offset s.file) 1

inductive Op where
  | pure (f : File → File)
  | read (k : Root) (dst : Nat)
  | write (k : Root) (value : File → Nat)
  | checkByte (e : MemoryEvent)
  | load (addr : File → Addr) (dst : Nat)
  | store (addr : File → Addr) (value : File → BitVec 8)
  | peek (p : Pointer) (dst : Nat)
  | poke (p : Pointer) (value : File → BitVec 8)

inductive Script where
  | finish
  | trap
  | issue (op : Op) (next : Script)
  | branch (test : File → Bool) (yes no : Script)

inductive Event where
  | read (k : Root) (n : Nat)
  | write (k : Root) (n : Nat)
  | memory (e : MemoryEvent)
  | heap (owner id a : Nat) (writing : Bool) (b : BitVec 8)
  | branch (choice : Bool)
  deriving DecidableEq

def action : Event → Option Action
  | .read k _ => some (.demand k.key)
  | .write k _ => some (.assign k.key [])
  | .heap _ _ p false _ => some (.demand (.privateCell p))
  | .heap _ _ p true _ => some (.assign (.privateCell p) [])
  | .memory _ | .branch _ => none

def data : Event → Option MemoryEvent
  | .memory e => some e
  | _ => none

abbrev Frame := Slots × Banks
abbrev Outcome (α : Type) := List Event × Option α

/-- One primitive. A rejected pointer logs its root demand but performs
neither a heap access nor a store. -/
def tick (rs : List Region) (s : Slots) (x : Banks) : Op → Outcome Frame
  | .pure f => ([],some (s.assign (f s.file),x))
  | .read k d => ([.read k (x.read k)],some (s.temp d (x.read k),x))
  | .write k f => ([.write k (f s.file)],some (s,x.write k (f s.file)))
  | .checkByte e =>
    match OperationalStep.access s.v.mem e with
    | none => ([],none)
    | some mem => ([.memory e],some (s.memory mem,x))
  | .load f d =>
    match s.v.mem (f s.file) with
    | none => ([],none)
    | some b => ([.memory ⟨false,f s.file,b⟩],some (s.temp d b.toNat,x))
  | .store f g =>
    let a := f s.file
    let b := g s.file
    match s.v.mem a with
    | none => ([],none)
    | some _ =>
      ([.memory ⟨true,a,b⟩],some (s.memory (fun p => if p = a then some b else s.v.mem p),x))
  | .peek p d =>
    let e := Event.read (.reg p.owner) (x.reg p.owner)
    match p.target rs s (x.reg p.owner) with
    | none => ([e],none)
    | some a =>
      ([e,.heap p.owner (p.id s.file) a false (x.heap a)],some (s.temp d (x.heap a).toNat,x))
  | .poke p f =>
    let e := Event.read (.reg p.owner) (x.reg p.owner)
    match p.target rs s (x.reg p.owner) with
    | none => ([e],none)
    | some a =>
      ([e,.heap p.owner (p.id s.file) a true (f s.file)],some (s,x.poke a (f s.file)))

def join {α β : Type} (r : Outcome α) (f : α → Outcome β) : Outcome β :=
  match r.2 with
  | none => (r.1,none)
  | some a =>
    let t := f a
    (r.1 ++ t.1,t.2)

def execute (rs : List Region) : Script → Frame → Outcome CPU
  | .finish, (s,x) => ([],some ⟨s.v,x⟩)
  | .trap, _ => ([],none)
  | .issue op rest, (s,x) => join (tick rs s x op) (execute rs rest)
  | .branch f l r, (s,x) =>
    let b := f s.file
    let t := if b then execute rs l (s,x) else execute rs r (s,x)
    (.branch b :: t.1,t.2)

/-- Compile a primitive to a demand tree. The pointer and the addressed
byte are independent demands. Visible effects stay in the continuation. -/
def lower (rs : List Region) (s : Slots) (k : Slots → Code) : Op → Code
  | .pure f => k (s.assign (f s.file))
  | .read r d => .ask r.key (fun n => k (s.temp d n))
  | .write r f => .put r.key [] (fun _ => f s.file) (k s)
  | .checkByte e =>
    match OperationalStep.access s.v.mem e with
    | none => .fault
    | some mem => k (s.memory mem)
  | .load f d =>
    match s.v.mem (f s.file) with
    | none => .fault
    | some b => k (s.temp d b.toNat)
  | .store f g =>
    match s.v.mem (f s.file) with
    | none => .fault
    | some _ => k (s.memory (fun p => if p = f s.file then some (g s.file) else s.v.mem p))
  | .peek p d =>
    .ask (.reg p.owner) fun ptr =>
      match p.target rs s ptr with
      | none => .fault
      | some a => .ask (.privateCell a) (fun n => k (s.temp d n))
  | .poke p f =>
    .ask (.reg p.owner) fun ptr =>
      match p.target rs s ptr with
      | none => .fault
      | some a => .put (.privateCell a) [] (fun _ => (f s.file).toNat) (k s)

def compile (rs : List Region) : Script → Slots → Code
  | .finish, s => .done s.v
  | .trap, _ => .fault
  | .issue op rest, s => lower rs s (compile rs rest) op
  | .branch f l r, s => if f s.file then compile rs l s else compile rs r s

def project (u : CPU) := (u.view,u.banks.cells)
def observe (r : Outcome CPU) := (r.1.filterMap action,r.2.map project)

theorem refinement (rs : List Region) (p : Script) (s : Slots) (x : Banks) :
    HiddenState.eval (compile rs p s) x.cells = observe (execute rs p (s,x)) := by
  induction p generalizing s x with
  | finish | trap => rfl
  | branch f l r ih il =>
    cases h : f s.file <;>
      simp [compile,execute,h,ih,il,observe,action]
  | issue op rest ih =>
    cases op with
    | pure f => exact ih _ _
    | read k d =>
      simp only [compile,lower,HiddenState.eval,get,ih,execute,tick,join,observe]
      rfl
    | write k f =>
      simp only [compile,lower,HiddenState.eval,set,ih,execute,tick,join,observe]
      rfl
    | checkByte e =>
      simp only [compile,lower,execute,tick]
      cases OperationalStep.access s.v.mem e with
      | none => rfl
      | some t => exact ih _ _
    | load f d =>
      simp only [compile,lower,execute,tick]
      cases s.v.mem (f s.file) with
      | none => rfl
      | some b => exact ih _ _
    | store f g =>
      simp only [compile,lower,execute,tick]
      cases s.v.mem (f s.file) with
      | none => rfl
      | some b => exact ih _ _
    | peek p d =>
      rw [compile,lower,HiddenState.eval,execute,tick]
      change (_,_) = _
      simp only [Banks.cells]
      cases p.target rs s (x.reg p.owner) with
      | none => rfl
      | some a =>
        simp only [HiddenState.eval,ih,observe,join]
        rfl
    | poke p f =>
      rw [compile,lower,HiddenState.eval,execute,tick]
      simp only [Banks.cells]
      cases p.target rs s (x.reg p.owner) with
      | none => rfl
      | some a =>
        simp only [HiddenState.eval,poke,ih,observe,join]
        rfl

#print axioms get
#print axioms set
#print axioms poke
#print axioms refinement
end NiuePay.OperationalMachine
