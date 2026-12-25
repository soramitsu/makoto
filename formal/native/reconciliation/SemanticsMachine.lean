import SemanticsPending

/-! An operational semantics for the scalar LLVM subset emitted at -O0 for
runtime-free bodies. One interpreter runs over two memories. The byte memory
has live regions, arbitrary stack placement, uninitialized bytes and stack
exhaustion. The cell memory has typed locations and no addresses. The
simulation theorem transfers every successful cell run to the byte memory.
Undefined behavior, including a misaligned access, is an explicit error. It
never counts as a result. The typed machine has a slot limit, which gives a
stack size sufficient for the byte machine to return. -/
namespace NiuePay.SemanticsMachine
open SemanticsPending
set_option autoImplicit false

abbrev Word := BitVec 64

inductive Ty | i1 | i8 | i32 | i64
  deriving DecidableEq, Repr

def Ty.size : Ty → Nat | .i1 => 1 | .i8 => 1 | .i32 => 4 | .i64 => 8

def Ty.bits : Ty → Nat | .i1 => 1 | .i8 => 8 | .i32 => 32 | .i64 => 64

/-- Integers of every width are kept zero extended. -/
def Ty.norm : Ty → Word → Word
  | .i1,v => BitVec.ofNat 64 (v.toNat % 2)
  | .i8,v => BitVec.ofNat 64 (v.toNat % 256)
  | .i32,v => BitVec.ofNat 64 (v.toNat % 4294967296)
  | .i64,v => v

/-- `cell` is a constant address of a scalar global or a struct field. The
index refers to an ordered table supplied with the program. -/
inductive Operand | reg (n : Nat) | lit (v : Word) | cell (index : Nat)
  deriving DecidableEq, Repr

inductive Bin | and | or | xor | shl | lshr
  deriving DecidableEq, Repr

inductive Cmp | eq | ne | uge
  deriving DecidableEq, Repr

inductive Instr
  | alloca (dst : Nat) (ty : Ty)
  | load (dst : Nat) (ty : Ty) (source : Operand)
  | store (ty : Ty) (value target : Operand)
  | bin (dst : Nat) (op : Bin) (ty : Ty) (left right : Operand)
  | cmp (dst : Nat) (op : Cmp) (ty : Ty) (left right : Operand)
  | zext (dst : Nat) (source target : Ty) (value : Operand)
  | trunc (dst : Nat) (source target : Ty) (value : Operand)
  | call (dst : Nat) (ty : Ty) (callee : String) (args : List (Ty × Operand))
  deriving DecidableEq, Repr

inductive Term
  | jump (label : Nat)
  | branch (cond : Operand) (yes no : Nat)
  | ret (ty : Ty) (value : Operand)
  | abort
  deriving DecidableEq, Repr

structure Block where
  label : Nat
  code : List Instr
  exit : Term
  deriving DecidableEq, Repr

structure Func where
  name : String
  result : Ty
  params : List Ty
  blocks : List Block
  deriving DecidableEq, Repr

inductive Stop
  | undefined      -- undefined behavior or an ill-formed program
  | exhausted      -- the stack could not supply a slot
  | placement      -- the environment returned an overlapping or unmapped slot
  | fuel           -- the observation bound ended
  | aborted        -- the program reported a failed assertion and exited
  deriving DecidableEq, Repr

abbrev Res := Except Stop

inductive Val (P : Type) | int (v : Word) | ptr (p : P)

structure Memory (σ P : Type) where
  cell : Nat → P
  alloc : Ty → σ → Res (P × σ)
  load : Ty → P → σ → Res Word
  store : Ty → P → Word → σ → Res σ
  mark : σ → Nat
  release : Nat → σ → σ

section Interpreter
variable {σ P : Type} (m : Memory σ P)

/-- The current value of each register. -/
abbrev Env (P : Type) := Nat → Option (Val P)

def Env.set (e : Env P) (d : Nat) (v : Val P) : Env P := fun n => bif n.beq d then some v else e n

def need {α : Type} : Option α → Res α
  | some x => .ok x
  | none => .error .undefined

def operand (e : Env P) : Operand → Res (Val P)
  | .reg n => need (e n)
  | .lit v => .ok (.int v)
  | .cell i => .ok (.ptr (m.cell i))

def integer (e : Env P) (x : Operand) : Res Word := do
  match ← operand m e x with
  | .int v => .ok v
  | .ptr _ => .error .undefined

def pointer (e : Env P) (x : Operand) : Res P := do
  match ← operand m e x with
  | .ptr p => .ok p
  | .int _ => .error .undefined

/-- LLVM gives no value to a shift by the width or more. -/
def Bin.apply (t : Ty) (a b : Word) : Bin → Res Word
  | .and => .ok (a &&& b)
  | .or => .ok (a ||| b)
  | .xor => .ok (a ^^^ b)
  | .shl => if (t.norm b).toNat < t.bits then .ok (a <<< (t.norm b).toNat) else .error .undefined
  | .lshr => if (t.norm b).toNat < t.bits then .ok (t.norm a >>> (t.norm b).toNat) else .error .undefined

def Cmp.value (a b : Word) : Cmp → Word
  | .eq => if a = b then 1 else 0
  | .ne => if a = b then 0 else 1
  | .uge => if b.toNat ≤ a.toNat then 1 else 0

abbrev Callee (σ : Type) := String → List Word → σ → Res (Word × σ)

def arguments (e : Env P) : List (Ty × Operand) → Res (List Word)
  | [] => .ok []
  | (t,x)::xs => do
    let v ← integer m e x
    let vs ← arguments e xs
    .ok (t.norm v::vs)

def one (callee : Callee σ) (e : Env P) (s : σ) : Instr → Res (Env P × σ)
  | .alloca d t => do
    let (p,s) ← m.alloc t s
    .ok (e.set d (.ptr p),s)
  | .load d t x => do
    let p ← pointer m e x
    let v ← m.load t p s
    .ok (e.set d (.int v),s)
  | .store t v x => do
    let a ← integer m e v
    let p ← pointer m e x
    let s ← m.store t p a s
    .ok (e,s)
  | .bin d op t a b => do
    let x ← integer m e a
    let y ← integer m e b
    let v ← op.apply t x y
    .ok (e.set d (.int (t.norm v)),s)
  | .cmp d op t a b => do
    let x ← integer m e a
    let y ← integer m e b
    .ok (e.set d (.int (op.value (t.norm x) (t.norm y))),s)
  | .zext d t _ a | .trunc d _ t a => do
    let x ← integer m e a
    .ok (e.set d (.int (t.norm x)),s)
  | .call d t f args => do
    let xs ← arguments m e args
    let (v,s) ← callee f xs s
    .ok (e.set d (.int (t.norm v)),s)

def straight (callee : Callee σ) : List Instr → Env P → σ → Res (Env P × σ)
  | [],e,s => .ok (e,s)
  | i::is,e,s => do
    let (e,s) ← one m callee e s i
    straight callee is e s

def walk (callee : Callee σ) (f : Func) : Nat → Nat → Env P → σ → Res (Word × σ)
  | 0,_,_,_ => .error .fuel
  | n+1,l,e,s => do
    let b ← need (f.blocks.find? (fun b => b.label == l))
    let (e,s) ← straight m callee b.code e s
    match b.exit with
    | .jump l => walk callee f n l e s
    | .branch c x y => do
      let v ← integer m e c
      walk callee f n (if v = 0 then y else x) e s
    | .ret t x => do
      let v ← integer m e x
      .ok (t.norm v,s)
    | .abort => .error .aborted

def bind (xs : List Word) : Env P := fun n => (xs[n]?).map .int

/-- Local slots of a frame die at its return. A frame starts at the first
listed block, whose label follows the parameters in LLVM's numbering. -/
def invoke (p : List Func) (steps : Nat) : Nat → Callee σ
  | 0,_,_,_ => .error .fuel
  | n+1,name,xs,s => do
    let f ← need (p.find? (fun f => f.name == name))
    if f.params.length = xs.length then
      let b ← need f.blocks.head?
      let (v,t) ← walk m (invoke p steps n) f steps b.label (bind xs) s
      .ok (v,m.release (m.mark s) t)
    else .error .undefined
end Interpreter

/-! ### Typed cells -/

structure Cell where
  ty : Ty
  value : Option Word

inductive Loc | glob (index : Nat) | slot (index : Nat)
  deriving DecidableEq

/-- Released slots keep their number, so no later slot is confused with them. -/
structure Cells where
  glob : List Cell
  slots : List (Option Cell)

def Cells.at (s : Cells) : Loc → Option Cell
  | .glob i => s.glob[i]?
  | .slot i => (s.slots[i]?).join

def Cells.put (s : Cells) (c : Cell) : Loc → Cells
  | .glob i => {s with glob := s.glob.set i c}
  | .slot i => {s with slots := s.slots.set i (some c)}

def cells (limit : Nat) : Memory Cells Loc where
  cell := .glob
  alloc t s :=
    if s.slots.length < limit then
      .ok (.slot s.slots.length,{s with slots := s.slots ++ [some ⟨t,none⟩]})
    else .error .exhausted
  load t p s :=
    match s.at p with
    | some ⟨u,some v⟩ => if u = t then .ok v else .error .undefined
    | _ => .error .undefined
  store t p v s :=
    match s.at p with
    | some ⟨u,_⟩ => if u = t then .ok (s.put ⟨t,some (t.norm v)⟩ p) else .error .undefined
    | none => .error .undefined
  mark s := s.slots.length
  release n s := {s with slots := s.slots.take n ++ List.replicate (s.slots.length - n) none}

/-! ### Little-endian byte memory -/

def split : Nat → Nat → List UInt8
  | 0,_ => []
  | n+1,x => UInt8.ofNat (x % 256)::split n (x / 256)

def join : List UInt8 → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * join bs

def fetch (h : Heap) : Nat → Nat → Option (List UInt8)
  | _,0 => some []
  | a,n+1 =>
    match h a,fetch h (a+1) n with
    | some b,some bs => some (b::bs)
    | _,_ => none

def put (h : Heap) : Nat → List (Option UInt8) → Heap
  | _,[] => h
  | a,b::bs => put (store h a b) (a+1) bs

/-- `regions` are the live process regions at entry, including every global
and heap object. `place` is the address of a global cell. `slot` is the
stack allocator's reply to the numbered request. -/
structure Layout where
  regions : List Span
  place : Nat → Nat
  slot : Nat → Option Nat

structure Bytes where
  heap : Heap
  live : List (Nat × Span)
  next : Nat

def within (p : Span) (a n : Nat) : Bool := p.base ≤ a && a + n ≤ p.base + p.size

/-- Every scalar in this subset has natural alignment on the target. -/
def Layout.valid (l : Layout) (s : Bytes) (a n : Nat) : Bool :=
  a % n == 0 && (l.regions ++ s.live.map Prod.snd).any (within · a n)

def apart (p q : Span) : Bool := p.base + p.size ≤ q.base || q.base + q.size ≤ p.base

def Layout.fresh (l : Layout) (s : Bytes) (p : Span) : Bool :=
  decide (p.base % p.size = 0 ∧ p.base + p.size ≤ 2^64) && (l.regions ++ s.live.map Prod.snd).all (apart p)

def bytes (l : Layout) : Memory Bytes Nat where
  cell := l.place
  alloc t s :=
    match l.slot s.next with
    | none => .error .exhausted
    | some a =>
      if l.fresh s ⟨a,t.size⟩ then
        .ok (a,⟨put s.heap a (List.replicate t.size none),(s.next,⟨a,t.size⟩)::s.live,s.next+1⟩)
      else .error .placement
  load t a s :=
    if l.valid s a t.size then
      match fetch s.heap a t.size with
      | some bs => if t = .i1 ∧ 2 ≤ join bs then .error .undefined else .ok (BitVec.ofNat 64 (join bs))
      | none => .error .undefined
    else .error .undefined
  store t a v s :=
    if l.valid s a t.size then
      .ok {s with heap := put s.heap a ((split t.size (t.norm v).toNat).map some)}
    else .error .undefined
  mark s := s.next
  release n s := {s with live := s.live.filter (fun x => x.1 < n)}

/-! ### Byte lemmas -/

theorem split_length (n x : Nat) : (split n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [split,ih]

theorem join_split (n x : Nat) : join (split n x) = x % 256^n := by
  induction n generalizing x with
  | zero => simp [split,join,Nat.mod_one]
  | succ n ih =>
    have b : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      simp [UInt8.toNat_ofNat']
    rw [split,join,ih,b,Nat.pow_succ,Nat.mul_comm (256^n) 256,Nat.mod_mul]

theorem read_back (t : Ty) (v : Word) :
    BitVec.ofNat 64 (join (split t.size v.toNat)) =
      BitVec.ofNat 64 (v.toNat % 256^t.size) := by
  rw [join_split]

theorem norm_size (t : Ty) (v : Word) :
    BitVec.ofNat 64 ((t.norm v).toNat % 256^t.size) = t.norm v := by
  cases t with
  | i1 | i8 | i32 =>
    apply BitVec.eq_of_toNat_eq
    simp only [Ty.size,Ty.norm,BitVec.toNat_ofNat]
    omega
  | i64 =>
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [Ty.size,Ty.norm,BitVec.toNat_ofNat]
    omega

theorem put_outside (h : Heap) (a x : Nat) (bs : List (Option UInt8))
    (out : x < a ∨ a + bs.length ≤ x) : put h a bs x = h x := by
  induction bs generalizing h a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at out
    rw [put,ih _ _ (by omega)]
    have ne : x ≠ a := by omega
    simp [store,ne]

theorem fetch_same (h k : Heap) (a n : Nat) (eq : ∀ x, a ≤ x → x < a+n → k x = h x) :
    fetch k a n = fetch h a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [fetch,fetch,eq a (by omega) (by omega),ih (a+1) (fun x lo hi => eq x (by omega) (by omega))]

theorem fetch_put (h : Heap) (a : Nat) (bs : List UInt8) :
    fetch (put h a (bs.map some)) a bs.length = some bs := by
  induction bs generalizing h a with
  | nil => rfl
  | cons b bs ih =>
    have here : put (store h a (some b)) (a+1) (bs.map some) a = some b := by
      rw [put_outside _ _ _ _ (by omega)]
      simp [store]
    simp only [List.map_cons,put,fetch,here,ih]

/-! ### Simulation -/

def address (l : Layout) : Loc → Option Nat
  | .glob i => some (l.place i)
  | .slot n => l.slot n

/-- A downward or upward growing stack that serves request `n` from its own
eight-byte slot, for the first `limit` requests. -/
structure Roomy (l : Layout) (base limit : Nat) : Prop where
  slot : ∀ n, n < limit → l.slot n = some (base + 8*n)
  regions : ∀ p ∈ l.regions, p.base + p.size ≤ base ∨ base + 8*limit ≤ p.base
  top : base + 8*limit ≤ 2^64
  aligned : base % 8 = 0

/-- A represented value. Uninitialized cells put no condition on bytes. A
stored `i1` occupies one byte, which holds zero or one. -/
def Holds (h : Heap) (a : Nat) (c : Cell) : Prop :=
  ∀ v, c.value = some v → ∃ bs, fetch h a c.ty.size = some bs ∧ BitVec.ofNat 64 (join bs) = v ∧
    (c.ty = .i1 → join bs < 2)

/-- The relation keeps the bytes of every process region outside the listed
global cells equal to the heap at entry. -/
structure Sim (l : Layout) (start : Heap) (c : Cells) (s : Bytes) : Prop where
  count : s.next = c.slots.length
  slots : ∀ n x, c.at (.slot n) = some x → ∃ a, l.slot n = some a ∧ (n,⟨a,x.ty.size⟩) ∈ s.live
  born : ∀ q ∈ s.live, q.1 < s.next
  stack : ∀ q ∈ s.live, ∀ p ∈ l.regions, apart p q.2
  placed : ∀ q ∈ s.live, l.slot q.1 = some q.2.base ∧ q.2.size ≤ 8
  aligned : ∀ p x a, c.at p = some x → address l p = some a → a % x.ty.size = 0
  globals : ∀ i x, c.at (.glob i) = some x → ∃ p ∈ l.regions, within p (l.place i) x.ty.size
  separate : ∀ p q x y a b, p ≠ q → c.at p = some x → c.at q = some y →
    address l p = some a → address l q = some b → apart ⟨a,x.ty.size⟩ ⟨b,y.ty.size⟩
  holds : ∀ p x a, c.at p = some x → address l p = some a → Holds s.heap a x
  frame : ∀ x, (∃ p ∈ l.regions, Contains p x) →
    (∀ i y, c.at (.glob i) = some y → ¬ Contains ⟨l.place i,y.ty.size⟩ x) → s.heap x = start x

def PtrRel (l : Layout) (p : Loc) (a : Nat) := address l p = some a

inductive ValRel (l : Layout) : Val Loc → Val Nat → Prop
  | int (v : Word) : ValRel l (.int v) (.int v)
  | ptr {p a} (h : PtrRel l p a) : ValRel l (.ptr p) (.ptr a)

def EnvRel (l : Layout) (e : Env Loc) (f : Env Nat) : Prop := ∀ n, Option.Rel (ValRel l) (e n) (f n)

theorem EnvRel.set {l : Layout} {e : Env Loc} {f : Env Nat} (t : EnvRel l e f) (d : Nat)
    {v : Val Loc} {w : Val Nat} (h : ValRel l v w) : EnvRel l (e.set d v) (f.set d w) := by
  intro n
  simp only [Env.set]
  cases n.beq d
  · exact t n
  · exact .some h

/-- Environment failures permitted when the ideal run succeeds. Neither can
happen on a stack with room for `limit` slots. -/
def Refused (l : Layout) (limit : Nat) (e : Stop) : Prop :=
  (e = .exhausted ∨ e = .placement) ∧ ¬ ∃ base, Roomy l base limit

/-- A successful typed run determines the byte run up to a refused slot. So
does a typed run that ends in a failed assertion. -/
def Matches (l : Layout) (limit : Nat) {α β : Type} (r : α → β → Prop) : Res α → Res β → Prop
  | .ok x,.ok y => r x y
  | .ok _,.error e => Refused l limit e
  | .error .aborted,.ok _ => False
  | .error .aborted,.error e => e = .aborted ∨ Refused l limit e
  | .error _,_ => True

theorem Matches.bind {l : Layout} {limit : Nat} {α β γ δ : Type} {r : α → β → Prop} {q : γ → δ → Prop}
    {x : Res α} {y : Res β} {f : α → Res γ} {g : β → Res δ} (h : Matches l limit r x y)
    (k : ∀ a b, r a b → Matches l limit q (f a) (g b)) : Matches l limit q (x >>= f) (y >>= g) := by
  cases x with
  | error e =>
    cases e with
    | aborted =>
      cases y with
      | error => exact h
      | ok => exact h.elim
    | _ => trivial
  | ok a =>
    cases y with
    | error e =>
      change Matches l limit q (f a) (.error e)
      cases f a with
      | error d =>
        cases d with
        | aborted => exact .inr h
        | _ => trivial
      | ok => exact h
    | ok b => exact k a b h

theorem Matches.mono {l : Layout} {limit : Nat} {α β : Type} {r q : α → β → Prop} {x : Res α} {y : Res β}
    (h : Matches l limit r x y) (k : ∀ a b, r a b → q a b) : Matches l limit q x y := by
  cases x with
  | error e =>
    cases e with
    | aborted => cases y <;> exact h
    | _ => trivial
  | ok a =>
    cases y with
    | error => exact h
    | ok b => exact k a b h

/-- Add a property of the byte result. -/
theorem Matches.also {l : Layout} {limit : Nat} {α β : Type} {r : α → β → Prop} {p : β → Prop}
    {x : Res α} {y : Res β} (h : Matches l limit r x y) (k : ∀ b, y = .ok b → p b) :
    Matches l limit (fun a b => r a b ∧ p b) x y := by
  cases x with
  | error e =>
    cases e with
    | aborted => cases y <;> exact h
    | _ => trivial
  | ok a =>
    cases y with
    | error => exact h
    | ok b => exact ⟨h,k b rfl⟩

variable {l : Layout} {start : Heap} {limit : Nat}

theorem same_value {α : Type} (x : Res α) : Matches l limit Eq x x := by
  cases x with
  | ok => rfl
  | error e =>
    cases e with
    | aborted => exact .inl rfl
    | _ => trivial

theorem lookup {e : Env Loc} {f : Env Nat} (h : EnvRel l e f) (n : Nat) :
    Matches l limit (ValRel l) (need (e n)) (need (f n)) := by
  have rel := h n
  cases left : e n with
  | none => trivial
  | some v =>
    cases right : f n with
    | none => rw [left,right] at rel; cases rel
    | some w =>
      rw [left,right] at rel
      cases rel with
      | some h => exact h

theorem operands {e : Env Loc} {f : Env Nat} (h : EnvRel l e f) (x : Operand) :
    Matches l limit (ValRel l) (operand (cells limit) e x) (operand (bytes l) f x) := by
  cases x with
  | reg n => exact lookup h n
  | lit v => exact .int v
  | cell i => exact .ptr rfl

theorem integers {e : Env Loc} {f : Env Nat} (h : EnvRel l e f) (x : Operand) :
    Matches l limit Eq (integer (cells limit) e x) (integer (bytes l) f x) := by
  refine (operands h x).bind fun a b rel => ?_
  cases rel with
  | int v => rfl
  | ptr => trivial

theorem pointers {e : Env Loc} {f : Env Nat} (h : EnvRel l e f) (x : Operand) :
    Matches l limit (PtrRel l) (pointer (cells limit) e x) (pointer (bytes l) f x) := by
  refine (operands h x).bind fun a b rel => ?_
  cases rel with
  | int v => trivial
  | ptr h => exact h

theorem argument {e : Env Loc} {f : Env Nat} (h : EnvRel l e f) (xs : List (Ty × Operand)) :
    Matches l limit Eq (arguments (cells limit) e xs) (arguments (bytes l) f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,x⟩ := x
    refine (integers h x).bind fun a b eq => ?_
    subst eq
    refine ih.bind fun as bs eq => ?_
    subst eq
    rfl

theorem apart_symm {p q : Span} (h : apart p q) : apart q p := by
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
  exact h.symm

theorem inside_live {c : Cells} {s : Bytes} (sim : Sim l start c s) {p : Loc} {x : Cell} {a : Nat}
    (hit : c.at p = some x) (at_ : address l p = some a) :
    ∃ q ∈ l.regions ++ s.live.map Prod.snd, within q a x.ty.size := by
  cases p with
  | glob i =>
    cases Option.some.inj at_
    obtain ⟨q,mem,ok⟩ := sim.globals i x hit
    exact ⟨q,List.mem_append.mpr (.inl mem),ok⟩
  | slot n =>
    obtain ⟨b,here,mem⟩ := sim.slots n x hit
    have eq : b = a := Option.some.inj (here.symm.trans at_)
    subst eq
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem mem)),by simp [within]⟩

theorem loads {c : Cells} {s : Bytes} (sim : Sim l start c s) (t : Ty) {p : Loc} {a : Nat}
    (rel : PtrRel l p a) : Matches l limit Eq ((cells limit).load t p c) ((bytes l).load t a s) := by
  simp only [cells,bytes]
  cases hit : c.at p with
  | none => trivial
  | some x =>
    obtain ⟨u,v⟩ := x
    cases v with
    | none => trivial
    | some v =>
      simp only
      by_cases same : u = t
      · subst same
        obtain ⟨q,mem,ok⟩ := inside_live sim hit rel
        have valid : l.valid s a u.size = true := by
          simp only [Layout.valid,Bool.and_eq_true,beq_iff_eq]
          exact ⟨sim.aligned p _ a hit rel,List.any_eq_true.mpr ⟨q,mem,ok⟩⟩
        obtain ⟨bs,got,value,bit⟩ := sim.holds p _ a hit rel v rfl
        have defined : ¬ (u = .i1 ∧ 2 ≤ join bs) := fun ⟨eq,big⟩ => Nat.not_lt.mpr big (bit eq)
        simp only [if_true,valid,got,if_neg defined]
        exact value.symm
      · simp only [if_neg same]
        trivial

theorem put_at {c : Cells} {p q : Loc} {x y : Cell} (hit : c.at p = some x) :
    (c.put y p).at q = if q = p then some y else c.at q := by
  cases p with
  | glob i =>
    have lt : i < c.glob.length := by
      simp only [Cells.at] at hit
      exact (List.getElem?_eq_some_iff.mp hit).1
    cases q with
    | glob j =>
      by_cases eq : j = i
      · subst eq; simp [Cells.at,Cells.put,lt]
      · have ne : i ≠ j := Ne.symm eq
        simp [Cells.at,Cells.put,ne,eq]
    | slot j => simp [Cells.at,Cells.put]
  | slot i =>
    have lt : i < c.slots.length := by
      simp only [Cells.at] at hit
      cases h : c.slots[i]? with
      | none => simp [h] at hit
      | some v => exact (List.getElem?_eq_some_iff.mp h).1
    cases q with
    | glob j => simp [Cells.at,Cells.put]
    | slot j =>
      by_cases eq : j = i
      · subst eq; simp [Cells.at,Cells.put,lt]
      · have ne : i ≠ j := Ne.symm eq
        simp [Cells.at,Cells.put,ne,eq]

theorem ty_put {c : Cells} {p q : Loc} {t : Ty} {o w : Option Word} {y : Cell}
    (hit : c.at p = some ⟨t,o⟩) (now : (c.put ⟨t,w⟩ p).at q = some y) :
    ∃ z, c.at q = some z ∧ z.ty = y.ty := by
  rw [put_at hit] at now
  split at now
  · rename_i eq
    subst eq
    exact ⟨_,hit,by rw [← Option.some.inj now]⟩
  · exact ⟨y,now,rfl⟩

theorem stores {c : Cells} {s : Bytes} (sim : Sim l start c s) (t : Ty) {p : Loc} {a : Nat}
    (rel : PtrRel l p a) (v : Word) :
    Matches l limit (Sim l start) ((cells limit).store t p v c) ((bytes l).store t a v s) := by
  simp only [cells,bytes]
  cases hit : c.at p with
  | none => trivial
  | some x =>
    obtain ⟨u,o⟩ := x
    simp only
    by_cases same : u = t
    case neg => simp only [if_neg same]; trivial
    subst same
    obtain ⟨q,mem,ok⟩ := inside_live sim hit rel
    have valid : l.valid s a u.size = true := by
      simp only [Layout.valid,Bool.and_eq_true,beq_iff_eq]
      exact ⟨sim.aligned p _ a hit rel,List.any_eq_true.mpr ⟨q,mem,ok⟩⟩
    simp only [if_true,valid]
    have len : ((split u.size (u.norm v).toNat).map some).length = u.size := by
      rw [List.length_map,split_length]
    have slotCount : (c.put ⟨u,some (u.norm v)⟩ p).slots.length = c.slots.length := by
      cases p <;> simp [Cells.put]
    constructor
    · exact sim.count.trans slotCount.symm
    · intro n y now
      obtain ⟨z,old,eq⟩ := ty_put hit now
      exact eq ▸ sim.slots n z old
    · exact sim.born
    · exact sim.stack
    · exact sim.placed
    · intro q y b now ab
      obtain ⟨z,old,eq⟩ := ty_put hit now
      exact eq ▸ sim.aligned q z b old ab
    · intro i y now
      obtain ⟨z,old,eq⟩ := ty_put hit now
      exact eq ▸ sim.globals i z old
    · intro q r x y b d ne hx hy ab ad
      obtain ⟨x',ox,ex⟩ := ty_put hit hx
      obtain ⟨y',oy,ey⟩ := ty_put hit hy
      rw [← ex,← ey]
      exact sim.separate q r x' y' b d ne ox oy ab ad
    · intro q y b now ab
      rw [put_at hit] at now
      split at now
      · rename_i eq
        subst eq
        cases Option.some.inj now
        cases Option.some.inj (ab.symm.trans rel)
        intro w hw
        cases Option.some.inj hw
        refine ⟨split u.size (u.norm v).toNat,?_,?_,?_⟩
        · have h := fetch_put s.heap a (split u.size (u.norm v).toNat)
          rwa [split_length] at h
        · rw [read_back,norm_size]
        · intro one
          change u = .i1 at one
          subst one
          rw [join_split]
          simp only [Ty.size,Ty.norm,BitVec.toNat_ofNat]
          omega
      · rename_i ne
        intro w hw
        obtain ⟨bs,got,value⟩ := sim.holds q y b now ab w hw
        refine ⟨bs,?_,value⟩
        rw [← got]
        apply fetch_same
        intro x lo hi
        apply put_outside
        have sep := sim.separate q p y _ b a ne now hit ab rel
        simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
        rw [len]
        omega
    · intro x inRegion outside
      have old : ∀ i y, c.at (.glob i) = some y → ¬ Contains ⟨l.place i,y.ty.size⟩ x := by
        intro i y hy
        by_cases eq : (Loc.glob i) = p
        · subst eq
          cases Option.some.inj (hit.symm.trans hy)
          have h := outside i ⟨u,some (u.norm v)⟩ (by rw [put_at hit,if_pos rfl])
          exact h
        · exact outside i y (by rw [put_at hit,if_neg eq]; exact hy)
      rw [← sim.frame x inRegion old]
      apply put_outside
      rw [len]
      cases p with
      | glob i =>
        cases Option.some.inj rel
        have h := old i _ hit
        simp only [Contains] at h
        omega
      | slot n =>
        obtain ⟨b,here,live⟩ := sim.slots n _ hit
        cases Option.some.inj (here.symm.trans rel)
        obtain ⟨r,mem,seen⟩ := inRegion
        have sep := sim.stack _ live r mem
        simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
        simp only [Contains] at seen
        omega

theorem at_alloc (c : Cells) (y : Cell) (q : Loc) :
    ({c with slots := c.slots ++ [some y]} : Cells).at q =
      if q = .slot c.slots.length then some y else c.at q := by
  cases q with
  | glob i => simp [Cells.at]
  | slot j =>
    simp only [Cells.at,Loc.slot.injEq]
    by_cases eq : j = c.slots.length
    · subst eq; simp
    · rw [if_neg eq]
      by_cases lt : j < c.slots.length
      · rw [List.getElem?_append_left lt]
      · have big : c.slots.length < j := by omega
        rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

theorem allocs {c : Cells} {s : Bytes} (sim : Sim l start c s) (t : Ty) :
    Matches l limit (fun x y => PtrRel l x.1 y.1 ∧ Sim l start x.2 y.2)
      ((cells limit).alloc t c) ((bytes l).alloc t s) := by
  simp only [cells,bytes]
  by_cases lt : c.slots.length < limit
  case neg => simp only [if_neg lt]; trivial
  simp only [if_pos lt]
  have small : t.size ≤ 8 := by cases t <;> decide
  have divides : ∀ x, x % 8 = 0 → x % t.size = 0 := by
    intro x hx
    cases t <;> simp only [Ty.size] <;> omega
  cases at_ : l.slot s.next with
  | none =>
    refine ⟨.inl rfl,fun ⟨base,room⟩ => ?_⟩
    rw [room.slot _ (by rw [sim.count]; exact lt)] at at_
    cases at_
  | some a =>
    simp only
    cases ok : l.fresh s ⟨a,t.size⟩ with
    | false =>
      refine ⟨.inr rfl,fun ⟨base,room⟩ => ?_⟩
      have lt' : s.next < limit := by rw [sim.count]; exact lt
      have eq := Option.some.inj ((room.slot _ lt').symm.trans at_)
      have yes : l.fresh s ⟨a,t.size⟩ = true := by
        simp only [Layout.fresh,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
        refine ⟨⟨divides a ?_,?_⟩,fun q mem => ?_⟩
        · have := room.aligned; omega
        · have := room.top; omega
        · simp only [apart,Bool.or_eq_true,decide_eq_true_eq]
          rcases List.mem_append.mp mem with mem | mem
          · have := room.regions q mem; omega
          · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
            have old := sim.born r hr
            obtain ⟨here,size⟩ := sim.placed r hr
            have same := Option.some.inj ((room.slot r.1 (by omega)).symm.trans here)
            omega
      rw [ok] at yes
      cases yes
    | true =>
      simp only [if_true]
      simp only [Layout.fresh,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      obtain ⟨⟨even,_⟩,free⟩ := ok
      have here : l.slot c.slots.length = some a := by rw [← sim.count]; exact at_
      have old : ∀ {q y}, q ≠ .slot c.slots.length →
          ({c with slots := c.slots ++ [some ⟨t,none⟩]} : Cells).at q = some y → c.at q = some y := by
        intro q y ne hy
        rwa [at_alloc,if_neg ne] at hy
      have away : ∀ {q y b}, c.at q = some y → address l q = some b →
          apart ⟨b,y.ty.size⟩ ⟨a,t.size⟩ := by
        intro q y b hy ab
        obtain ⟨r,mem,inside⟩ := inside_live sim hy ab
        have sep := free r mem
        simp only [apart,within,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at sep inside ⊢
        omega
      refine ⟨here,?_⟩
      constructor
      · simp [sim.count]
      · intro n y hy
        rw [at_alloc] at hy
        split at hy
        · rename_i eq
          cases Option.some.inj hy
          cases Loc.slot.inj eq
          exact ⟨a,here,by rw [← sim.count]; exact List.mem_cons_self⟩
        · obtain ⟨b,ab,mem⟩ := sim.slots n y hy
          exact ⟨b,ab,List.mem_cons_of_mem _ mem⟩
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (sim.born q rest)
      · intro q mem p hp
        rcases List.mem_cons.mp mem with rfl | rest
        · exact apart_symm (free p (List.mem_append.mpr (.inl hp)))
        · exact sim.stack q rest p hp
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact ⟨at_,small⟩
        · exact sim.placed q rest
      · intro q y b hy ab
        by_cases eq : q = .slot c.slots.length
        · subst eq
          rw [at_alloc,if_pos rfl] at hy
          cases Option.some.inj hy
          cases Option.some.inj (here.symm.trans ab)
          exact even
        · exact sim.aligned q y b (old eq hy) ab
      · intro i y hy
        exact sim.globals i y (old (by simp) hy)
      · intro q r x y b d ne hx hy ab ad
        by_cases eq : q = .slot c.slots.length
        · subst eq
          rw [at_alloc,if_pos rfl] at hx
          cases Option.some.inj hx
          cases Option.some.inj (here.symm.trans ab)
          exact apart_symm (away (old (Ne.symm ne) hy) ad)
        · by_cases eq' : r = .slot c.slots.length
          · subst eq'
            rw [at_alloc,if_pos rfl] at hy
            cases Option.some.inj hy
            cases Option.some.inj (here.symm.trans ad)
            exact away (old eq hx) ab
          · exact sim.separate q r x y b d ne (old eq hx) (old eq' hy) ab ad
      · intro q y b hy ab
        rw [at_alloc] at hy
        split at hy
        · cases Option.some.inj hy
          intro v hv
          cases hv
        · intro v hv
          obtain ⟨bs,got,value⟩ := sim.holds q y b hy ab v hv
          refine ⟨bs,?_,value⟩
          rw [← got]
          apply fetch_same
          intro x lo hi
          apply put_outside
          have sep := away hy ab
          simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
          rw [List.length_replicate]
          omega
      · intro x inRegion outside
        rw [← sim.frame x inRegion (fun i y hy => outside i y (by
          rw [at_alloc,if_neg (by simp)]; exact hy))]
        apply put_outside
        obtain ⟨r,mem,seen⟩ := inRegion
        have sep := free r (List.mem_append.mpr (.inl mem))
        simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
        simp only [Contains] at seen
        rw [List.length_replicate]
        omega

theorem at_release (c : Cells) (n : Nat) (q : Loc) :
    ((cells limit).release n c).at q = match q with
      | .glob i => c.at (.glob i)
      | .slot j => if j < n then c.at (.slot j) else none := by
  cases q with
  | glob i => rfl
  | slot j =>
    simp only [cells,Cells.at]
    by_cases lt : j < n
    · rw [if_pos lt]
      by_cases inside : j < c.slots.length
      · rw [List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt lt]
      · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
    · rw [if_neg lt]
      by_cases short : c.slots.length ≤ j
      · rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      · rw [List.getElem?_append_right (by simp; omega),List.getElem?_replicate]
        split <;> rfl

theorem releases {c : Cells} {s : Bytes} (sim : Sim l start c s) (n : Nat) (le : n ≤ s.next) :
    Sim l start ((cells limit).release n c) ((bytes l).release n s) := by
  have old : ∀ {q y}, ((cells limit).release n c).at q = some y → c.at q = some y := by
    intro q y h
    rw [at_release] at h
    cases q with
    | glob i => exact h
    | slot j =>
      simp only at h
      split at h
      · exact h
      · cases h
  constructor
  · have := sim.count
    simp only [cells,bytes,List.length_append,List.length_take,List.length_replicate]
    omega
  · intro j y h
    obtain ⟨a,here,mem⟩ := sim.slots j y (old h)
    rw [at_release] at h
    simp only at h
    split at h
    · rename_i lt
      exact ⟨a,here,List.mem_filter.mpr ⟨mem,decide_eq_true lt⟩⟩
    · cases h
  · exact fun q mem => sim.born q (List.mem_filter.mp mem).1
  · exact fun q mem => sim.stack q (List.mem_filter.mp mem).1
  · exact fun q mem => sim.placed q (List.mem_filter.mp mem).1
  · exact fun q y a h => sim.aligned q y a (old h)
  · exact fun i y h => sim.globals i y (old h)
  · exact fun q r x y a b ne hx hy => sim.separate q r x y a b ne (old hx) (old hy)
  · exact fun q y a h => sim.holds q y a (old h)
  · intro x inRegion outside
    exact sim.frame x inRegion (fun i y h => outside i y (by rw [at_release]; exact h))

/-! ### Whole calls -/

/-- Numbers of allocations never decrease, so a release cannot free a slot
belonging to an earlier caller. -/
def Agrees (l : Layout) (start : Heap) (limit : Nat) (f : Callee Cells) (g : Callee Bytes) :=
  ∀ name xs c s, Sim l start c s → Matches l limit
    (fun x y => x.1 = y.1 ∧ Sim l start x.2 y.2 ∧ s.next ≤ y.2.next) (f name xs c) (g name xs s)

theorem instruction {f : Callee Cells} {g : Callee Bytes} (nested : Agrees l start limit f g)
    {e : Env Loc} {k : Env Nat} (env : EnvRel l e k) {c : Cells} {s : Bytes}
    (sim : Sim l start c s) (i : Instr) :
    Matches l limit (fun x y => EnvRel l x.1 y.1 ∧ Sim l start x.2 y.2 ∧ s.next ≤ y.2.next)
      (one (cells limit) f e c i) (one (bytes l) g k s i) := by
  cases i with
  | alloca d t =>
    refine Matches.bind (r := fun x y => (PtrRel l x.1 y.1 ∧ Sim l start x.2 y.2) ∧ s.next ≤ y.2.next)
      ?_ fun a b h => ⟨env.set _ (.ptr h.1.1),h.1.2,h.2⟩
    have base := allocs (limit := limit) sim t
    have grows : ∀ y, (bytes l).alloc t s = .ok y → s.next ≤ y.2.next := by
      intro y ok
      simp only [bytes] at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok; exact Nat.le_succ _
        · cases ok
    exact base.also grows
  | load d t x =>
    refine (pointers env x).bind fun p a rel => ?_
    refine (loads sim t rel).bind fun v w eq => ?_
    exact ⟨env.set _ (eq ▸ .int v),sim,Nat.le_refl _⟩
  | store t v x =>
    refine (integers env v).bind fun a b eq => ?_
    subst eq
    refine (pointers env x).bind fun p q rel => ?_
    refine Matches.bind (r := fun x y => Sim l start x y ∧ s.next = y.next) ?_
      fun a b h => ⟨env,h.1,Nat.le_of_eq h.2⟩
    have base := stores (limit := limit) sim t rel a
    have same : ∀ y, (bytes l).store t q a s = .ok y → s.next = y.next := by
      intro y ok
      simp only [bytes] at ok
      split at ok
      · cases ok; rfl
      · cases ok
    exact base.also same
  | bin d op t a b =>
    refine (integers env a).bind fun x y eq => ?_
    subst eq
    refine (integers env b).bind fun u v eq => ?_
    subst eq
    refine (same_value (op.apply t x u)).bind fun v w eq => ?_
    subst eq
    exact ⟨env.set _ (.int _),sim,Nat.le_refl _⟩
  | cmp d op t a b =>
    refine (integers env a).bind fun x y eq => ?_
    subst eq
    refine (integers env b).bind fun u v eq => ?_
    subst eq
    exact ⟨env.set _ (.int _),sim,Nat.le_refl _⟩
  | zext d t u a | trunc d t u a =>
    refine (integers env a).bind fun x y eq => ?_
    subst eq
    exact ⟨env.set _ (.int _),sim,Nat.le_refl _⟩
  | call d t name args =>
    refine (argument env args).bind fun xs ys eq => ?_
    subst eq
    refine (nested name xs c s sim).bind fun x y h => ?_
    exact ⟨env.set _ (h.1 ▸ .int _),h.2.1,h.2.2⟩

theorem sequence {f : Callee Cells} {g : Callee Bytes} (nested : Agrees l start limit f g)
    (is : List Instr)
    {e : Env Loc} {k : Env Nat} (env : EnvRel l e k) {c : Cells} {s : Bytes} (sim : Sim l start c s) :
    Matches l limit (fun x y => EnvRel l x.1 y.1 ∧ Sim l start x.2 y.2 ∧ s.next ≤ y.2.next)
      (straight (cells limit) f is e c) (straight (bytes l) g is k s) := by
  induction is generalizing e k c s with
  | nil => exact ⟨env,sim,Nat.le_refl _⟩
  | cons i is ih =>
    refine (instruction nested env sim i).bind fun x y h => ?_
    exact (ih h.1 h.2.1).mono
      fun u v r => ⟨r.1,r.2.1,Nat.le_trans h.2.2 r.2.2⟩

theorem walks {f : Callee Cells} {g : Callee Bytes} (nested : Agrees l start limit f g)
    (body : Func) (n label : Nat)
    {e : Env Loc} {k : Env Nat} (env : EnvRel l e k) {c : Cells} {s : Bytes} (sim : Sim l start c s) :
    Matches l limit (fun x y => x.1 = y.1 ∧ Sim l start x.2 y.2 ∧ s.next ≤ y.2.next)
      (walk (cells limit) f body n label e c) (walk (bytes l) g body n label k s) := by
  induction n generalizing label e k c s with
  | zero => trivial
  | succ n ih =>
    simp only [walk]
    cases found : body.blocks.find? (fun b => b.label == label) with
    | none => trivial
    | some b =>
      refine (sequence nested b.code env sim).bind fun x y h => ?_
      obtain ⟨env',sim',le⟩ := h
      have again : ∀ label, Matches l limit (fun x y => x.1 = y.1 ∧ Sim l start x.2 y.2 ∧ s.next ≤ y.2.next)
          (walk (cells limit) f body n label x.1 x.2) (walk (bytes l) g body n label y.1 y.2) := by
        intro label
        exact (ih label env' sim').mono fun u v r => ⟨r.1,r.2.1,Nat.le_trans le r.2.2⟩
      cases b.exit with
      | jump j => exact again j
      | branch q yes no =>
        refine (integers env' q).bind fun u v eq => ?_
        subst eq
        exact again _
      | ret t v =>
        refine (integers env' v).bind fun u w eq => ?_
        subst eq
        exact ⟨rfl,sim',le⟩
      | abort => exact .inl rfl

theorem binds (xs : List Word) : EnvRel l (bind xs) (bind xs) := by
  intro n
  simp only [bind]
  cases xs[n]? with
  | none => exact .none
  | some x => exact .some (.int x)

/-- Any successful or aborted run on typed cells is matched by the byte machine for
every layout, prior heap and stack placement. The only other outcomes are
stack exhaustion and an allocator reply that breaks its contract, and both
are impossible on a stack with room for `limit` slots. -/
theorem simulation (p : List Func) (steps n : Nat) :
    Agrees l start limit (invoke (cells limit) p steps n) (invoke (bytes l) p steps n) := by
  induction n with
  | zero => intro _ _ _ _ _; trivial
  | succ n ih =>
    intro name xs c s sim
    simp only [invoke]
    cases found : p.find? (fun f => f.name == name) with
    | none => trivial
    | some f =>
      change Matches l limit _ (if f.params.length = xs.length then _ else _)
        (if f.params.length = xs.length then _ else _)
      by_cases arity : f.params.length = xs.length
      case neg => simp only [if_neg arity]; trivial
      simp only [if_pos arity]
      cases f.blocks.head? with
      | none => trivial
      | some b =>
        refine (walks ih f steps b.label (binds xs) sim).bind fun x y h => ?_
        have start : (cells limit).mark c = (bytes l).mark s := sim.count.symm
        refine ⟨h.1,?_,h.2.2⟩
        rw [start]
        exact releases (limit := limit) h.2.1 s.next h.2.2

#print axioms join_split
#print axioms fetch_put
#print axioms loads
#print axioms stores
#print axioms allocs
#print axioms releases
#print axioms simulation
end NiuePay.SemanticsMachine
