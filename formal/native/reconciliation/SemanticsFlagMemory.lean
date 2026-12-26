import SemanticsFlagMachine

/-! The byte memory, GMP on bytes and the relation to the block memory.

A GMP integer is the structure `{ int alloc; int size; limb *d; }` with its
limbs in little-endian order at `d`. `Mpz` relates those bytes to an `Int`.
`Lawful` states what the three GMP functions do to bytes. Their values are the
definitions of `RuntimeMixed`. The laws do not fix where GMP keeps limbs or
what it does to spare limbs. -/
namespace NiuePay.SemanticsFlagMemory
open SemanticsPending SemanticsMachine SemanticsFlagMachine
set_option autoImplicit false

/-! ### Layout and state -/

/-- `grant` is the address that the allocator gives to the numbered request
of the program. `arena` holds the addresses where GMP keeps limbs. `known` is
the choice of `llvm.objectsize`. -/
structure Space extends Layout where
  grant : Nat → Option Nat
  arena : Nat → Bool
  known : Bool

structure State where
  heap : Heap
  live : List (Nat × Span)
  next : Nat
  objs : List (Nat × Span)
  asks : Nat

def spans (l : Space) (s : State) : List Span := l.regions ++ s.live.map Prod.snd ++ s.objs.map Prod.snd

/-- An access lies in one live object and has the given alignment. -/
def valid (l : Space) (s : State) (align a n : Nat) : Bool := a % align == 0 && (spans l s).any (within · a n)

/-- What the program may assume about new memory. -/
def fresh (l : Space) (s : State) (align : Nat) (p : Span) : Bool :=
  decide (p.base % align = 0 ∧ p.base + p.size < 2^64) && (spans l s).all (apart p) &&
    (List.range p.size).all (fun i => !l.arena (p.base + i))

def grab (h : Heap) (a n : Nat) : List (Option UInt8) := (List.range n).map fun i => h (a + i)

/-- GMP as called by the program. A failed allocation inside GMP is `exhausted`. -/
structure Gmp where
  run : String → List (Val Nat) → Heap → Res (Option Word × Heap)

section Library
variable (l : Space) (g : Gmp) (s : State)
abbrev Answer := Res (Option (Val Nat) × State)

def object (a : Nat) : Option (Nat × Span) := s.objs.find? fun q => q.2.base == a

def drop (a : Nat) : Res (Span × State) :=
  match object s a with
  | some q => .ok (q.2,{s with objs := s.objs.filter fun x => x.1 != q.1})
  | none => .error .undefined

/-- `bytes` are what `realloc` copied. The rest of the object is undefined. -/
def grow (n : Nat) (bytes : List (Option UInt8)) : Res (Nat × State) :=
  match l.grant s.asks with
  | none => .error .exhausted
  | some a =>
    if fresh l s 16 ⟨a,n⟩ then
      .ok (a,{s with
        heap := put s.heap a (bytes ++ List.replicate (n - bytes.length) none)
        objs := (s.asks,⟨a,n⟩)::s.objs
        asks := s.asks + 1})
    else .error .placement

def length (h : Heap) : Nat → Nat → Option Nat
  | _,0 => none
  | a,n+1 =>
    match h a with
    | some b => if b = 0 then some 0 else (length h (a+1) n).map (· + 1)
    | none => none

def strlen (a : Nat) : Res Nat :=
  match length s.heap a (2^64) with
  | some k => if valid l s 1 a (k+1) then .ok k else .error .undefined
  | none => .error .undefined

def remaining (a : Nat) : Word :=
  match s.objs.find? fun q => within q.2 a 1 with
  | some q => BitVec.ofNat 64 (q.2.base + q.2.size - a)
  | none => BitVec.allOnes 64

def extern (name : String) (args : List (Item Nat (List (Option UInt8)))) : Answer :=
  match args with
  | [.val (.ptr a)] =>
    bif name == "free" then do
      let (_,s) ← drop s a
      .ok (none,s)
    else bif name == "strlen" then do
      let n ← strlen l s a
      .ok (some (.int (BitVec.ofNat 64 n)),s)
    else bif name == "__gmpz_get_ui" then do
      let (v,h) ← g.run name [.ptr a] s.heap
      .ok (v.map .int,{s with heap := h})
    else .error .undefined
  | [.val (.int n)] =>
    bif name == "malloc" then do
      let (a,s) ← grow l s n.toNat []
      .ok (some (.ptr a),s)
    else .error .undefined
  | [.val (.ptr a),.val (.int n)] =>
    bif name == "realloc" then do
      let (q,t) ← drop s a
      let (b,s) ← grow l t n.toNat (grab s.heap a (min q.size n.toNat))
      .ok (some (.ptr b),s)
    else bif name == "__gmpz_set_ui" || name == "__gmpz_set_si" then do
      let (v,h) ← g.run name [.ptr a,.int n] s.heap
      .ok (v.map .int,{s with heap := h})
    else .error .undefined
  | [.val (.ptr d),.val (.ptr a),.val (.int n)] =>
    bif name == "__strcpy_chk" then do
      let k ← strlen l s a
      if k < n.toNat ∧ valid l s 1 d (k+1) = true ∧ apart ⟨d,k+1⟩ ⟨a,k+1⟩ = true then
        .ok (some (.ptr d),{s with heap := put s.heap d (grab s.heap a (k+1))})
      else .error .undefined
    else .error .undefined
  | [.val (.ptr a),.val (.int _),.val (.int _),.val (.int _)] =>
    bif name == "llvm.objectsize.i64.p0" then
      .ok (some (.int (if l.known then remaining s a else BitVec.allOnes 64)),s)
    else .error .undefined
  | _ => .error .undefined
end Library

def flat (l : Space) (g : Gmp) : Model State Nat (List (Option UInt8)) where
  cell := l.place
  alloc t s :=
    match l.slot s.next with
    | none => .error .exhausted
    | some a =>
      if fresh l s t.size ⟨a,t.size⟩ then
        .ok (a,{s with heap := put s.heap a (List.replicate t.size none),
                       live := (s.next,⟨a,t.size⟩)::s.live, next := s.next + 1})
      else .error .placement
  load t a s :=
    if valid l s t.size a t.size then
      match fetch s.heap a t.size with
      | some bs => if t = .i1 ∧ 2 ≤ join bs then .error .undefined else .ok (BitVec.ofNat 64 (join bs))
      | none => .error .undefined
    else .error .undefined
  store t a v s :=
    if valid l s t.size a t.size then
      .ok {s with heap := put s.heap a ((split t.size (t.norm v).toNat).map some)}
    else .error .undefined
  mark s := s.next
  release n s := {s with live := s.live.filter (fun x => x.1 < n)}
  room n al s :=
    match l.slot s.next with
    | none => .error .exhausted
    | some a =>
      if fresh l s al ⟨a,n⟩ then
        .ok (a,{s with heap := put s.heap a (List.replicate n none),
                       live := (s.next,⟨a,n⟩)::s.live, next := s.next + 1})
      else .error .placement
  aligned n a _ := if a % n = 0 then .ok () else .error .undefined
  loadp a s :=
    if valid l s 8 a 8 then
      match fetch s.heap a 8 with
      | some bs => .ok (join bs)
      | none => .error .undefined
    else .error .undefined
  storep a v s :=
    if valid l s 8 a 8 then .ok {s with heap := put s.heap a ((split 8 v).map some)} else .error .undefined
  take n a s := if valid l s 8 a n then .ok (grab s.heap a n) else .error .undefined
  give n bs a s :=
    if valid l s 8 a n ∧ bs.length = n then .ok {s with heap := put s.heap a bs} else .error .undefined
  /- `inbounds` keeps both addresses in one object, or at its end. -/
  shift a w s :=
    let b := ((a : Int) + w.toInt).toNat
    if 0 ≤ (a : Int) + w.toInt ∧ (spans l s).any (fun q => within q a 0 && within q b 0) = true then .ok b
    else .error .undefined
  extern name args s := extern l g s name args

/-! ### GMP integers in bytes -/

/-- The three words of an `mpz_t` and the limbs in use. -/
structure Shape where
  alloc : Nat
  size : Nat
  d : Nat
  limbs : List UInt8

/-- `size` is a 32-bit two's complement count, negative for a negative integer. -/
def Shape.count (s : Shape) : Nat := if s.size < 2^31 then s.size else 2^32 - s.size

structure Mpz (l : Space) (h : Heap) (a : Nat) (v : Int) (s : Shape) : Prop where
  alloc : ∃ bs, fetch h a 4 = some bs ∧ join bs = s.alloc
  size : ∃ bs, fetch h (a+4) 4 = some bs ∧ join bs = s.size
  d : ∃ bs, fetch h (a+8) 8 = some bs ∧ join bs = s.d
  aligned : s.d % 8 = 0
  room : s.count ≤ s.alloc
  limbs : fetch h s.d (8*s.count) = some s.limbs
  value : v = if s.size < 2^31 then (join s.limbs : Int) else -(join s.limbs : Int)
  normal : s.count = 0 ∨ 256^(8*s.count-8) ≤ join s.limbs
  arena : ∀ x, Contains ⟨s.d,8*s.alloc⟩ x → l.arena x = true

/-- Every live integer has its value in the bytes. No two share a byte.
`full` asks for at least one limb of storage in each. -/
def Integers (l : Space) (h : Heap) (full : Prop) (live : Nat → Prop) (value : RuntimeMixed.Heap) : Prop :=
  ∃ shape : Nat → Shape,
    (∀ a, live a → Mpz l h a (value a) (shape a) ∧ (∀ x, Contains ⟨a,16⟩ x → l.arena x = false) ∧
      (full → 1 ≤ (shape a).alloc)) ∧
    ∀ a b, live a → live b → a ≠ b →
      apart ⟨a,16⟩ ⟨b,16⟩ ∧ apart ⟨(shape a).d,8*(shape a).alloc⟩ ⟨(shape b).d,8*(shape b).alloc⟩

/-- The three GMP functions by the definitions of `RuntimeMixed`: name,
arguments, integer, written bytes of its structure, result and new values. -/
inductive Contract (value : RuntimeMixed.Heap) :
    String → List (Val Nat) → Nat → Nat → Option Word → RuntimeMixed.Heap → Prop
  | set_ui (a : Nat) (x : Word) : Contract value "__gmpz_set_ui" [.ptr a,.int x] a 16 none
      (RuntimeMixed.put value a (RuntimeMixed.setUi x))
  | set_si (a : Nat) (x : Word) : Contract value "__gmpz_set_si" [.ptr a,.int x] a 16 none
      (RuntimeMixed.put value a (RuntimeMixed.setSi x))
  | get_ui (a : Nat) : Contract value "__gmpz_get_ui" [.ptr a] a 0 (some (RuntimeMixed.getUi (value a))) value

/-- A call on a live integer returns, unless some live integer has no limb of
its own and GMP cannot allocate one. A setter changes the integer's three words
and the arena only. The reader takes a pointer to constant data. -/
def Lawful (l : Space) (g : Gmp) : Prop :=
  ∀ value name args a n answer after, Contract value name args a n answer after →
  ∀ h full live, Integers l h full live value → live a →
    (∃ k, g.run name args h = .ok (answer,k) ∧ Integers l k full live after ∧
      ∀ x, ¬ Contains ⟨a,n⟩ x → l.arena x = false → k x = h x) ∨
    (g.run name args h = .error .exhausted ∧ ¬ full)

/-! ### Blocks in bytes -/

def address (l : Space) : Place → Option Nat
  | .glob i => some (l.place i)
  | .slot n => l.slot n
  | .obj n => l.grant n

/-- The value of a field at an address. Integers of GMP are related by `Integers`. -/
def Shown (l : Space) (h : Heap) (a : Nat) : Kind → Datum → Prop
  | .int t,.word v => ∃ bs, fetch h a t.size = some bs ∧ BitVec.ofNat 64 (join bs) = v ∧ (t = .i1 → join bs < 2)
  | .ptr,.ref r => ∃ b bs, address l r.loc = some b ∧ fetch h a 8 = some bs ∧ join bs = b + r.off
  | .mpz,_ => True
  | _,_ => False

/-- Fixed data of one run. `held` lists the objects that the program may free. -/
structure Setup where
  l : Space
  start : Heap
  held : List (Nat × Span)
  limit : Nat
  cap : Nat
  full : Prop

/-- Room for `limit` slots of 16 bytes and for new objects of 64 bytes. -/
structure Roomy (w : Setup) (sb hb : Nat) : Prop where
  slot : ∀ n, n < w.limit → w.l.slot n = some (sb + 16*n)
  grant : ∀ n, w.held.length ≤ n → n < w.cap → w.l.grant n = some (hb + 64*n)
  stack : ∀ p ∈ w.l.regions ++ w.held.map Prod.snd, apart ⟨sb,16*w.limit⟩ p
  heap : ∀ p ∈ w.l.regions ++ w.held.map Prod.snd, apart ⟨hb,64*w.cap⟩ p
  both : apart ⟨sb,16*w.limit⟩ ⟨hb,64*w.cap⟩
  top : sb + 16*w.limit < 2^64 ∧ hb + 64*w.cap < 2^64
  aligned : sb % 16 = 0 ∧ hb % 16 = 0
  arena : ∀ x, Contains ⟨sb,16*w.limit⟩ x ∨ Contains ⟨hb,64*w.cap⟩ x → w.l.arena x = false

/-- Enough memory for the run, and storage in every GMP integer. -/
def Setup.room (w : Setup) : Prop := w.full ∧ ∃ sb hb, Roomy w sb hb

def Live (l : Space) (c : Blocks) (a : Nat) : Prop :=
  ∃ p b f x, c.at p = some b ∧ f ∈ b.fields ∧ f.kind = .mpz ∧ address l p = some x ∧ a = x + f.off

structure Sim (w : Setup) (c : Blocks) (s : State) : Prop where
  count : s.next = c.slots.length
  short : c.slots.length ≤ w.limit
  asks : s.asks = c.objs.length
  grown : w.held.length ≤ s.asks ∧ s.asks ≤ max w.held.length w.cap
  slots : ∀ n b, c.at (.slot n) = some b → ∃ a, w.l.slot n = some a ∧ (n,⟨a,b.size⟩) ∈ s.live
  objs : ∀ n b, c.at (.obj n) = some b → ∃ a, w.l.grant n = some a ∧ (n,⟨a,b.size⟩) ∈ s.objs
  born : ∀ q ∈ s.live, q.1 < s.next
  made : ∀ q ∈ s.objs, ∃ b, c.at (.obj q.1) = some b ∧ w.l.grant q.1 = some q.2.base ∧ q.2.size = b.size
  positive : ∀ q ∈ s.objs, 0 < q.2.size
  placed : ∀ q ∈ s.live, w.l.slot q.1 = some q.2.base ∧ q.2.size ≤ 16
  granted : ∀ q ∈ s.objs, q ∈ w.held ∨ (w.held.length ≤ q.1 ∧ q.2.size ≤ 64)
  away : ∀ q ∈ s.live ++ s.objs, ∀ p ∈ w.l.regions, apart p q.2
  clear : ∀ p ∈ spans w.l s, p.base + p.size < 2^64 ∧ ∀ x, Contains p x → w.l.arena x = false
  aligned : ∀ p b a, c.at p = some b → address w.l p = some a → a % b.align = 0
  globals : ∀ i b, c.at (.glob i) = some b → ∃ p ∈ w.l.regions, within p (w.l.place i) b.size
  separate : ∀ p q b d x y, p ≠ q → c.at p = some b → c.at q = some d →
    address w.l p = some x → address w.l q = some y → apart ⟨x,b.size⟩ ⟨y,d.size⟩
  inside : ∀ p b, c.at p = some b → (∀ f ∈ b.fields, f.off + f.kind.size ≤ b.size) ∧
    b.fields.Pairwise fun f g => f.clear g.off g.kind.size
  holds : ∀ p b a, c.at p = some b → address w.l p = some a →
    ∀ f ∈ b.fields, Shown w.l s.heap (a + f.off) f.kind f.value
  numbers : ∃ value, (∀ p b a, c.at p = some b → address w.l p = some a →
    ∀ f ∈ b.fields, f.kind = .mpz → f.value = .big (value (a + f.off))) ∧
    Integers w.l s.heap w.room (Live w.l c) value
  frame : ∀ x, (∃ p ∈ w.l.regions, Contains p x) →
    (∀ i b, c.at (.glob i) = some b → ¬ Contains ⟨w.l.place i,b.size⟩ x) → s.heap x = w.start x
  kept : ∀ p b a, c.at p = some b → address w.l p = some a → b.kept = true →
    ∀ x, Contains ⟨a,b.size⟩ x → s.heap x = w.start x

end NiuePay.SemanticsFlagMemory
