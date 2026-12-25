import SemanticsMachine
import RuntimeMixedModel

/-! The LLVM subset of `SemanticsMachine` with pointers as values, areas
larger than a word, heap objects, C strings and calls to GMP. An instruction
of the old subset keeps its old meaning, because its step is
`SemanticsMachine.one`. One interpreter again runs over two memories. The byte
memory `flat` has numeric addresses, a heap whose addresses the environment
chooses and GMP integers in their three-word layout. The block memory `blocks`
has named blocks with typed fields. A GMP integer is one field there and its
value is an `Int`. -/
namespace NiuePay.SemanticsFlagMachine
open SemanticsPending SemanticsMachine
set_option autoImplicit false

/-! ### Programs -/

inductive Arg | int (ty : Ty) (value : Operand) | ptr (value : Operand) | raw (reg : Nat)
  deriving DecidableEq, Repr

/-- Where a call puts its result. -/
inductive Want | nothing | int (dst : Nat) (ty : Ty) | ptr (dst : Nat)
  deriving DecidableEq, Repr

inductive Op
  | base (i : Instr)
  | room (dst size align : Nat)
  /- The alignment that an access states beyond the natural one. -/
  | aligned (n : Nat) (value : Operand)
  | loadp (dst : Nat) (source : Operand)
  | storep (value target : Operand)
  /- `load [2 x i64]` and `store [2 x i64]`, which copy a structure bytewise. -/
  | take (dst size : Nat) (source : Operand)
  | give (size reg : Nat) (target : Operand)
  | shift (dst : Nat) (start index : Operand)
  | sext (dst : Nat) (source target : Ty) (value : Operand)
  | add (dst : Nat) (ty : Ty) (left right : Operand)
  | call (want : Want) (callee : String) (args : List Arg)
  deriving DecidableEq, Repr

inductive Exit | base (t : Term) | void | retp (value : Operand)
  deriving DecidableEq, Repr

structure Part where
  label : Nat
  code : List Op
  exit : Exit
  deriving DecidableEq, Repr

structure Proc where
  name : String
  params : Nat
  parts : List Part
  deriving DecidableEq, Repr

/-! ### One interpreter for both memories -/

/-- An argument or a parameter. -/
inductive Item (P R : Type) | val (v : Val P) | raw (r : R)

abbrev Target (σ P R : Type) := String → List (Item P R) → σ → Res (Option (Val P) × σ)

structure Model (σ P R : Type) extends Memory σ P where
  room : Nat → Nat → σ → Res (P × σ)
  aligned : Nat → P → σ → Res Unit
  loadp : P → σ → Res P
  storep : P → P → σ → Res σ
  take : Nat → P → σ → Res R
  give : Nat → R → P → σ → Res σ
  shift : P → Word → σ → Res P
  extern : Target σ P R

structure Regfile (P R : Type) where
  vals : Env P
  raws : Nat → Option R

section Interpreter
variable {σ P R : Type} (m : Model σ P R)

def Regfile.set (e : Regfile P R) (d : Nat) (v : Val P) : Regfile P R := {e with vals := e.vals.set d v}

/-- A callee as the old instruction set sees it. -/
def plain (callee : Target σ P R) : Callee σ := fun name xs s => do
  match ← callee name (xs.map fun x => .val (.int x)) s with
  | (some (.int v),s) => .ok (v,s)
  | _ => .error .undefined

def given (e : Regfile P R) : List Arg → Res (List (Item P R))
  | [] => .ok []
  | .int t x::xs => do
    let v ← integer m.toMemory e.vals x
    let vs ← given e xs
    .ok (.val (.int (t.norm v))::vs)
  | .ptr x::xs => do
    let p ← pointer m.toMemory e.vals x
    let vs ← given e xs
    .ok (.val (.ptr p)::vs)
  | .raw n::xs => do
    let r ← need (e.raws n)
    let vs ← given e xs
    .ok (.raw r::vs)

def keep (e : Regfile P R) : Want → Option (Val P) → Res (Regfile P R)
  | .nothing,none => .ok e
  | .int d t,some (.int v) => .ok (e.set d (.int (t.norm v)))
  | .ptr d,some (.ptr p) => .ok (e.set d (.ptr p))
  | _,_ => .error .undefined

def signed (source target : Ty) (v : Word) : Word :=
  target.norm (if 2^(source.bits-1) ≤ (source.norm v).toNat
    then source.norm v - BitVec.ofNat 64 (2^source.bits) else source.norm v)

def step (callee : Target σ P R) (e : Regfile P R) (s : σ) : Op → Res (Regfile P R × σ)
  | .base i => do
    let (v,s) ← one m.toMemory (plain callee) e.vals s i
    .ok ({e with vals := v},s)
  | .room d n a => do
    let (p,s) ← m.room n a s
    .ok (e.set d (.ptr p),s)
  | .aligned n x => do
    let p ← pointer m.toMemory e.vals x
    let _ ← m.aligned n p s
    .ok (e,s)
  | .loadp d x => do
    let p ← pointer m.toMemory e.vals x
    let v ← m.loadp p s
    .ok (e.set d (.ptr v),s)
  | .storep v x => do
    let a ← pointer m.toMemory e.vals v
    let p ← pointer m.toMemory e.vals x
    let s ← m.storep p a s
    .ok (e,s)
  | .take d n x => do
    let p ← pointer m.toMemory e.vals x
    let r ← m.take n p s
    .ok ({e with raws := fun k => bif k.beq d then some r else e.raws k},s)
  | .give n v x => do
    let r ← need (e.raws v)
    let p ← pointer m.toMemory e.vals x
    let s ← m.give n r p s
    .ok (e,s)
  | .shift d x i => do
    let p ← pointer m.toMemory e.vals x
    let v ← integer m.toMemory e.vals i
    let q ← m.shift p v s
    .ok (e.set d (.ptr q),s)
  | .sext d t u a => do
    let x ← integer m.toMemory e.vals a
    .ok (e.set d (.int (signed t u x)),s)
  | .add d t a b => do
    let x ← integer m.toMemory e.vals a
    let y ← integer m.toMemory e.vals b
    .ok (e.set d (.int (t.norm (x+y))),s)
  | .call w f args => do
    let xs ← given m e args
    let (v,s) ← callee f xs s
    let e ← keep e w v
    .ok (e,s)

def along (callee : Target σ P R) : List Op → Regfile P R → σ → Res (Regfile P R × σ)
  | [],e,s => .ok (e,s)
  | i::is,e,s => do
    let (e,s) ← step m callee e s i
    along callee is e s

def travel (callee : Target σ P R) (f : Proc) : Nat → Nat → Regfile P R → σ → Res (Option (Val P) × σ)
  | 0,_,_,_ => .error .fuel
  | n+1,l,e,s => do
    let b ← need (f.parts.find? (fun b => b.label == l))
    let (e,s) ← along m callee b.code e s
    match b.exit with
    | .base (.jump l) => travel callee f n l e s
    | .base (.branch c x y) => do
      let v ← integer m.toMemory e.vals c
      travel callee f n (if v = 0 then y else x) e s
    | .base (.ret t x) => do
      let v ← integer m.toMemory e.vals x
      .ok (some (.int (t.norm v)),s)
    | .base .abort => .error .aborted
    | .void => .ok (none,s)
    | .retp x => do
      let p ← pointer m.toMemory e.vals x
      .ok (some (.ptr p),s)

def entry (xs : List (Item P R)) : Regfile P R where
  vals n := match xs[n]? with
    | some (.val v) => some v
    | _ => none
  raws n := match xs[n]? with
    | some (.raw r) => some r
    | _ => none

/-- A name without a body in the program is a call to the environment. -/
def execute (p : List Proc) (steps : Nat) : Nat → Target σ P R
  | 0,_,_,_ => .error .fuel
  | n+1,name,xs,s =>
    match p.find? (fun f => f.name == name) with
    | none => m.extern name xs s
    | some f =>
      if f.params = xs.length then do
        let b ← need f.parts.head?
        let (v,t) ← travel m (execute p steps n) f steps b.label (entry xs) s
        .ok (v,m.release (m.mark s) t)
      else .error .undefined
end Interpreter

/-! ### Named blocks with typed fields -/

inductive Kind | int (t : Ty) | ptr | mpz
  deriving DecidableEq, Repr

def Kind.size : Kind → Nat | .int t => t.size | .ptr => 8 | .mpz => 16
def Kind.align : Kind → Nat | .int t => t.size | .ptr => 8 | .mpz => 8

inductive Place | glob (index : Nat) | slot (index : Nat) | obj (index : Nat)
  deriving DecidableEq, Repr

structure Ref where
  loc : Place
  off : Nat
  deriving DecidableEq, Repr

inductive Datum | word (v : Word) | ref (r : Ref) | big (z : Int)
  deriving DecidableEq, Repr

structure Field where
  off : Nat
  kind : Kind
  value : Datum
  deriving DecidableEq, Repr

/-- Bytes without a field have no value that the block memory knows. `kept`
says that no byte of the block was written since the entry of the run. -/
structure Area where
  size : Nat
  align : Nat
  fields : List Field
  kept : Bool
  deriving DecidableEq, Repr

/-- A returned frame leaves its slots dead. A freed object stays dead. -/
structure Blocks where
  glob : List Area
  slots : List (Option Area)
  objs : List (Option Area)
  deriving DecidableEq, Repr

def Blocks.at (s : Blocks) : Place → Option Area
  | .glob i => s.glob[i]?
  | .slot i => (s.slots[i]?).join
  | .obj i => (s.objs[i]?).join

def Blocks.put (s : Blocks) (b : Area) : Place → Blocks
  | .glob i => {s with glob := s.glob.set i b}
  | .slot i => {s with slots := s.slots.set i (some b)}
  | .obj i => {s with objs := s.objs.set i (some b)}

def Field.clear (f : Field) (o n : Nat) : Bool := f.off + f.kind.size ≤ o || o + n ≤ f.off

def Area.find (b : Area) (o : Nat) : Option Field := b.fields.find? (fun f => f.off == o)

/-- New fields for the bytes from `o` to `o+n`. Every older field that shares
a byte with them is lost. -/
def Area.lay (b : Area) (o n : Nat) (fs : List Field) : Area :=
  {b with fields := fs ++ b.fields.filter (·.clear o n), kept := false}

def Area.even (b : Area) (r : Ref) (n : Nat) : Bool := b.align % n == 0 && r.off % n == 0

def Blocks.get (s : Blocks) (k : Kind) (r : Ref) : Res Datum :=
  match s.at r.loc with
  | none => .error .undefined
  | some b =>
    match b.find r.off with
    | none => .error .undefined
    | some f => bif decide (f.kind = k) && b.even r k.align then .ok f.value else .error .undefined

def Blocks.set (s : Blocks) (k : Kind) (d : Datum) (r : Ref) : Res Blocks :=
  match s.at r.loc with
  | none => .error .undefined
  | some b =>
    bif b.even r k.align && decide (r.off + k.size ≤ b.size) then
      .ok (s.put (b.lay r.off k.size [⟨r.off,k,d⟩]) r.loc)
    else .error .undefined

/-- Part of a block, with offsets counted from its first byte. -/
structure Piece where
  size : Nat
  fields : List Field

/-- A GMP integer owns memory, so a bytewise copy of one is not an integer. -/
def Area.piece (b : Area) (o n : Nat) : Piece :=
  ⟨n,(b.fields.filter fun f => decide (o ≤ f.off) && decide (f.off + f.kind.size ≤ o + n) &&
    !decide (f.kind = .mpz)).map fun f => {f with off := f.off - o}⟩

def Blocks.grab (s : Blocks) (align n : Nat) (r : Ref) : Res Piece :=
  match s.at r.loc with
  | none => .error .undefined
  | some b =>
    bif b.even r align && decide (r.off + n ≤ b.size) then .ok (b.piece r.off n) else .error .undefined

def Blocks.lay (s : Blocks) (align : Nat) (p : Piece) (r : Ref) : Res Blocks :=
  match s.at r.loc with
  | none => .error .undefined
  | some b =>
    bif b.even r align && decide (r.off + p.size ≤ b.size) then
      .ok (s.put (b.lay r.off p.size (p.fields.map fun f => {f with off := r.off + f.off})) r.loc)
    else .error .undefined

/-- The number of bytes before the first zero byte. -/
def Area.length (b : Area) (o : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    match b.find o with
    | some ⟨_,.int .i8,.word v⟩ => if v = 0 then some 0 else (b.length (o+1) n).map (· + 1)
    | _ => none

/-- The largest object that the run may request, and the largest slot. -/
def Blocks.objectLimit : Nat := 64
def Blocks.slotLimit : Nat := 16

def Blocks.drop (s : Blocks) : Ref → Res (Area × Blocks)
  | ⟨.obj k,0⟩ =>
    match (s.objs[k]?).join with
    | some b => .ok (b,{s with objs := s.objs.set k none})
    | none => .error .undefined
  | _ => .error .undefined

/-- A new object, whose first bytes may hold what `realloc` copied. -/
def Blocks.grow (s : Blocks) (cap n : Nat) (fields : List Field) : Res (Ref × Blocks) :=
  bif decide (s.objs.length < cap) && decide (0 < n) && decide (n ≤ Blocks.objectLimit) then
    .ok (⟨.obj s.objs.length,0⟩,{s with objs := s.objs ++ [some ⟨n,16,fields,false⟩]})
  else .error .exhausted

section Environment
variable (cap : Nat) (known : Bool) (s : Blocks)
abbrev Reply := Res (Option (Val Ref) × Blocks)

def Blocks.free (r : Ref) : Reply := do
  let (_,s) ← s.drop r
  .ok (none,s)

def Blocks.malloc (n : Word) : Reply := do
  let (r,s) ← s.grow cap n.toNat []
  .ok (some (.ptr r),s)

def Blocks.realloc (r : Ref) (n : Word) : Reply := do
  let (b,s) ← s.drop r
  let (r,s) ← s.grow cap n.toNat (b.piece 0 (min b.size n.toNat)).fields
  .ok (some (.ptr r),s)

def Blocks.strlen (r : Ref) : Res Nat :=
  match s.at r.loc with
  | none => .error .undefined
  | some b => need (b.length r.off (b.size - r.off))

/-- `__strcpy_chk` stops the process when the size it was given is too small.
Overlapping arguments have no defined result. -/
def Blocks.strcpy (d r : Ref) (n : Word) : Reply := do
  let k ← s.strlen r
  bif decide (k < n.toNat) && !decide (d.loc = r.loc) then do
    let p ← s.grab 1 (k+1) r
    let s ← s.lay 1 p d
    .ok (some (.ptr d),s)
  else .error .undefined

/-- `llvm.objectsize` may give the bytes that remain in the object or, when
it does not know them, the largest word. -/
def Blocks.objectsize (r : Ref) : Res Word :=
  bif known then
    match r.loc,s.at r.loc with
    | .obj _,some b => if r.off < b.size then .ok (BitVec.ofNat 64 (b.size - r.off)) else .error .undefined
    | _,_ => .error .undefined
  else .ok (BitVec.allOnes 64)

/-- An integer that GMP owns. -/
def Blocks.number (r : Ref) : Res Int := do
  match ← s.get .mpz r with
  | .big z => .ok z
  | _ => .error .undefined

/-- GMP by the definitions of `RuntimeMixed`. -/
def Blocks.assign (r : Ref) (z : Int) : Reply := do
  let _ ← s.number r
  let s ← s.set .mpz (.big z) r
  .ok (none,s)

def Blocks.extern (name : String) (args : List (Item Ref Piece)) : Reply :=
  match args with
  | [.val (.ptr r)] =>
    bif name == "free" then s.free r
    else bif name == "strlen" then do
      let n ← s.strlen r
      .ok (some (.int (BitVec.ofNat 64 n)),s)
    else bif name == "__gmpz_get_ui" then do
      let z ← s.number r
      .ok (some (.int (RuntimeMixed.getUi z)),s)
    else .error .undefined
  | [.val (.int n)] => bif name == "malloc" then s.malloc cap n else .error .undefined
  | [.val (.ptr r),.val (.int n)] =>
    bif name == "realloc" then s.realloc cap r n
    else bif name == "__gmpz_set_ui" then s.assign r (RuntimeMixed.setUi n)
    else bif name == "__gmpz_set_si" then s.assign r (RuntimeMixed.setSi n)
    else .error .undefined
  | [.val (.ptr d),.val (.ptr r),.val (.int n)] =>
    bif name == "__strcpy_chk" then s.strcpy d r n else .error .undefined
  | [.val (.ptr r),.val (.int _),.val (.int _),.val (.int _)] =>
    bif name == "llvm.objectsize.i64.p0" then do
      let n ← s.objectsize known r
      .ok (some (.int n),s)
    else .error .undefined
  | _ => .error .undefined
end Environment

/-- `limit` slots, `cap` object numbers and the choice of `llvm.objectsize`. -/
def blocks (limit cap : Nat) (known : Bool) : Model Blocks Ref Piece where
  cell i := ⟨.glob i,0⟩
  alloc t s :=
    if s.slots.length < limit then
      .ok (⟨.slot s.slots.length,0⟩,{s with slots := s.slots ++ [some ⟨t.size,t.size,[],false⟩]})
    else .error .exhausted
  load t r s := do
    match ← s.get (.int t) r with
    | .word v => .ok v
    | _ => .error .undefined
  store t r v s := s.set (.int t) (.word (t.norm v)) r
  mark s := s.slots.length
  release n s := {s with slots := s.slots.take n ++ List.replicate (s.slots.length - n) none}
  room n a s :=
    bif decide (s.slots.length < limit) && decide (n ≤ Blocks.slotLimit) && (a == 8 || a == 16) then
      .ok (⟨.slot s.slots.length,0⟩,{s with slots := s.slots ++ [some ⟨n,a,[],false⟩]})
    else .error .exhausted
  aligned n r s :=
    match s.at r.loc with
    | some b => bif b.even r n then .ok () else .error .undefined
    | none => .error .undefined
  loadp r s := do
    match ← s.get .ptr r with
    | .ref q => .ok q
    | _ => .error .undefined
  storep r q s :=
    match s.at q.loc with
    | some b => bif q.off == 0 || decide (q.off ≤ b.size) then s.set .ptr (.ref q) r else .error .undefined
    | none => .error .undefined
  take n r s := s.grab 8 n r
  give n p r s := bif p.size == n then s.lay 8 p r else .error .undefined
  shift r w s :=
    match s.at r.loc with
    | some b =>
      bif decide (w.toNat < 2^63) && decide (r.off + w.toNat ≤ b.size) then .ok ⟨r.loc,r.off + w.toNat⟩
      else .error .undefined
    | none => .error .undefined
  extern name args s := s.extern cap known name args

end NiuePay.SemanticsFlagMachine
