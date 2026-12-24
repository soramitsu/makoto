import ConditionCoverage

/-! Data dependencies of the observed normal memory paths. A route is one
Mem_read, Mem_read__1, Mem_set or Mem_set__1. Consecutive routes retain
their order. A reply index counts prior memory calls, starting at zero. -/
namespace NiuePay.MemoryCalls
open RetailDecode (Registers Memory Effect Transfer cut putX putV xreg vec)
open SailMemory (Plan Offset gather)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

inductive Addr where
  | sp
  | x (i : Nat)
  | add (a : Addr) (delta : Offset)
  | mask64 (a : Addr)
  | plus (a : Addr) (delta : Nat)
  deriving DecidableEq

def Addr.eval (r : Registers) : Addr → Nat
  | .sp => cut (r 31) 64
  | .x i => cut (xreg r i) 64
  | .add a d => cut (a.eval r + cut (d.value r) 64) 64
  | .mask64 a => cut (a.eval r) 64
  | .plus a k => cut (a.eval r + k) 64

structure Source where
  vector : Bool
  i : Nat
  bits : Nat
  deriving DecidableEq

def Source.read (r : Registers) (x : Source) : Nat :=
  cut ((if x.vector then vec r else xreg r) x.i) x.bits

inductive Payload where
  | one (x : Source)
  | concat (high low : Source)
  deriving DecidableEq

def join (low high bits : Nat) := low + (high <<< bits)

def Payload.eval (r : Registers) : Payload → Nat
  | .one x => x.read r
  | .concat hi lo => join (lo.read r) (hi.read r) lo.bits

structure Route where
  address : Addr
  bytes : Nat
  joint : Bool
  payload : Option Payload
  deriving DecidableEq

/-- Accesses are viewed at the Mem_* helper boundary. A load carries its
returned word. A store carries the word supplied by the issuing body. -/
structure Packet where
  store : Bool
  address : Nat
  bytes : Nat
  joint : Bool
  data : Nat
  deriving DecidableEq

def Route.call (r : Registers) (m : Memory) (p : Route) : Option Packet := do
  let a := p.address.eval r
  match p.payload with
  | some v => return ⟨true,a,p.bytes,p.joint,v.eval r⟩
  | none => return ⟨false,a,p.bytes,p.joint,← gather m a p.bytes⟩

inductive Reply where
  | whole (i : Nat)
  | extract (i hi lo : Nat)
  | extend (i fromBits toBits : Nat)
  deriving DecidableEq

def Reply.eval (xs : List Packet) : Reply → Option Nat
  | .whole i => do return (← xs[i]?).data
  | .extract i hi lo => do
    let x ← xs[i]?
    guard (lo ≤ hi ∧ hi < x.bytes*8)
    return cut (x.data >>> lo) (hi-lo+1)
  | .extend i n w => do
    let x ← xs[i]?
    guard (n = x.bytes*8 ∧ n ≤ w)
    return x.data

structure Sink where
  vector : Bool
  i : Nat
  bits : Nat
  value : Reply
  deriving DecidableEq

abbrev Writes := List (Nat × Nat)

def Sink.emit (xs : List Packet) (q : Sink) : Option Writes := do
  let v ← q.value.eval xs
  return (if q.vector then putV else putX) q.i (cut v q.bits)

structure Wire where
  routes : List Route
  dest : List Sink
  sp : Option Addr
  deriving DecidableEq

/-- The source writes SP after the data registers. Preserve that distinction
here. The retail list places writeback first. -/
structure Trace where
  calls : List Packet
  dest : Writes
  base : Writes
  deriving DecidableEq

def Trace.writes (t : Trace) := t.base ++ t.dest

def Wire.run (r : Registers) (m : Memory) (w : Wire) : Option Trace := do
  let xs ← w.routes.mapM (Route.call r m)
  let ds ← w.dest.mapM (Sink.emit xs)
  let base := match w.sp with
    | some a => [(31,a.eval r)]
    | none => []
  return ⟨xs,ds.flatten,base⟩

structure Choices where
  split : Wire
  combined : Option (Wire × Wire)
  deriving DecidableEq

def Choices.pick (q : Choices) (lse big : Bool) :=
  match q.combined with
  | some (lo,hi) => if lse then (if big then hi else lo) else q.split
  | none => q.split

def base (p : Plan) : Addr := if p.n = 31 then .sp else .x p.n

def displacement : Offset → Offset
  | .imm x => .imm (x % 2^64)
  | .reg m k => .reg m k

def adjusted (c : Bool) (p : Plan) (off : Offset) : Addr :=
  let a := Addr.add (base p) (displacement off)
  if c then .mask64 a else a

def first (c : Bool) (p : Plan) (off : Offset) :=
  if p.post then base p else adjusted c p off

def src (p : Plan) (i : Nat) : Source := ⟨p.simd,i,p.size*8⟩

def regWidth (p : Plan) := if p.simd || p.size == 8 then p.size*8 else 32

def reads (p : Plan) (joint big : Bool) : List Sink :=
  let bits := p.size*8
  let reg := regWidth p
  let result := if reg == bits then Reply.whole 0 else .extend 0 bits reg
  let low := Reply.extract 0 (bits-1) 0
  let high := Reply.extract 0 (bits*2-1) bits
  if p.pair then
    if joint then
      [⟨p.simd,p.d,reg,if big then high else low⟩,
       ⟨p.simd,p.second,reg,if big then low else high⟩]
    else [⟨p.simd,p.d,reg,.whole 0⟩,⟨p.simd,p.second,reg,.whole 1⟩]
  else [⟨p.simd,p.d,reg,result⟩]

def routes (p : Plan) (a : Addr) (joint big : Bool) : List Route :=
  let x := src p p.d
  let y := src p p.second
  let value := fun v => if p.store then some v else none
  if p.pair then
    if joint then
      [⟨a,p.size*2,true,value (if big then .concat x y else .concat y x)⟩]
    else [⟨.plus a 0,p.size,false,value (.one x)⟩,
          ⟨.plus a p.size,p.size,false,value (.one y)⟩]
  else [⟨a,p.size,false,value (.one x)⟩]

def wire (c : Bool) (p : Plan) (off : Offset) (joint big : Bool) : Wire :=
  ⟨routes p (first c p off) joint big, if p.store then [] else reads p joint big,
   if p.writeback then some (adjusted c p off) else none⟩

def choices (c : Bool) (p : Plan) (off : Offset) : Choices :=
  ⟨wire c p off false false, if p.pair && !p.simd then
    some (wire c p off true false,wire c p off true true) else none⟩

def joint (p : Plan) (lse : Bool) := p.pair && !p.simd && lse

theorem pick (c : Bool) (p : Plan) (off : Offset) (lse big : Bool) :
    (choices c p off).pick lse big = wire c p off (joint p lse) big := by
  have same : wire c p off false false = wire c p off false big := by
    simp [wire,routes,reads]
  unfold choices Choices.pick joint
  cases p.pair && !p.simd <;> cases lse <;> cases big <;> first | rfl | exact same

/-- Facts required for interpreting register widths and writeback. -/
def supported (p : Plan) : Bool :=
  (p.size == 8 || (p.size == 1 && !p.pair && !p.simd) || (p.size == 16 && p.simd)) &&
  (!p.writeback || (p.n == 31 && p.simd))

structure Paths where
  sail : Choices
  generated : Choices
  deriving DecidableEq

def Paths.side (ps : Paths) (c : Bool) := if c then ps.generated else ps.sail

def paths (p : Plan) (off : Offset) : Paths := ⟨choices false p off,choices true p off⟩

theorem side (c : Bool) (p : Plan) (off : Offset) :
    (paths p off).side c = choices c p off := by cases c <;> rfl

end NiuePay.MemoryCalls
