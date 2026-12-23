import SignedTreeSyntax
import DispatchGoals
import SignedSliceGoals

/-! Cuts occupy seven logical slots and three Core slots per depth.
Operand references are translated separately to the two layouts.
Each signed operation contributes one checked row and one fresh binder. -/
namespace Makoto.S1.SignedTree
open Projection
open Cross (Vars Facts array asNum less bounds required)
open SignedSlice (signed castTo)
open Forest (Cursor Piece version)

def Shape.inputs (q : Shape) : Vars :=
  Dispatch.inputs 3 ++ (List.range q.factors.length).map (fun i => ("x0_c" ++ toString i,.int))

def Shape.entry (q : Shape) : Facts :=
  let fs := List.range q.factors.length
  [array 0 q.n0,array 1 q.n1,array 2 q.n2,word 64 (.iv 3),word 8 (.iv 4),word 64 (.iv 5)] ++
  fs.map (fun i => signed (.iv (6+i))) ++ [less 3 q.u,less 5 q.v] ++
  q.factors.zipIdx.flatMap (fun (b,i) => SignedSlice.bounds b (6+i))

def Shape.atDepth (q : Shape) (d : Nat) := q.base+7*d
def Shape.root (q : Shape) (d : Nat) (r : Nat) :=
  if d = 0 ∨ r = 1 then r else q.atDepth (d-1)+1+(if r = 0 then 0 else 1)

def Shape.cut (q : Shape) (d : Nat) (b : Bool) : Dispatch.Cut :=
  ⟨q.sizes,[0,2],
    ⟨q.root d,fun _ => d,q.atDepth d,5*d,2*d,0⟩,b,seed b q.u q.v,d⟩

def Shape.offset (q : Shape) := q.atDepth q.loops.length
def Shape.addr (q : Shape) (j : Nat) :=
  if j < q.factors.length then 6+j else q.offset+(j-q.factors.length)

def Op.term (q : Shape) : Op → E .int
  | .count i => .iv (q.atDepth i+6)
  | .add x y => .add (.iv (q.addr x)) (.iv (q.addr y))
  | .sub x y => .sub (.iv (q.addr x)) (.iv (q.addr y))
  | .mul x y => .mul (.iv (q.addr x)) (.iv (q.addr y))
  | .div x y => .tdiv (.iv (q.addr x)) (.iv (q.addr y))
  | .rem x y => .tmod (.iv (q.addr x)) (.iv (q.addr y))

def Op.kind : Op → String
  | .div .. | .rem .. => "div_zero"
  | _ => "overflow"

def Op.claim (q : Shape) (o : Op) : E .prop :=
  match o with
  | .div x y | .rem x y =>
    .and (.ne (.iv (q.addr y)) (.num 0))
      (.pnot (.and (.eq (.iv (q.addr x)) (SignedSlice.literal (-9223372036854775808)))
        (.eq (.iv (q.addr y)) (SignedSlice.literal (-1)))))
  | _ => signed (o.term q)

def Shape.k (q : Shape) := q.offset+q.ops.length

def Shape.cursor (q : Shape) : Chain.Cursor :=
  ⟨q.root q.loops.length,fun _ => q.loops.length,0,q.k+6,q.site,2*q.loops.length,0⟩

def Shape.names (q : Shape) (count : Nat) : Vars :=
  q.cursor.grantVars ++ (List.range count).map (fun i => ArrayCall.temp (q.cursor.temp+1+i))

def Shape.arg (q : Shape) (r : Nat) :=
  bounds (q.cursor.root r) (q.k+9+2*r) (.iv (q.k+2*r)) (.iv (q.k+2*r+1))

def Shape.pair (q : Shape) (r : Nat) (vs : Vars) (hs : Facts) :=
  let v := vs ++ q.names (2*r)
  let x := q.k+2*r
  [row "fill" (q.site+2+r) "bounds" 1 v hs (.le (.iv x) (.iv (x+1))),
   row "fill" (q.site+2+r) "bounds" 2 v hs (.le (.iv (x+1)) (.len (.bv (q.cursor.root r))))]

def Shape.ranges (q : Shape) (vs : Vars) (hs : Facts) : List Row :=
  let one := hs ++ q.cursor.grant
  let two := one ++ q.arg 0
  let three := two ++ q.arg 1
  let ready := three ++ q.arg 2
  let all := vs ++ q.names 6
  q.pair 0 vs one ++ q.pair 1 vs two ++ q.pair 2 vs three ++
   [row "fill" (q.site+5) "precondition" 1 all ready (required (q.cursor.root 0) (q.k+9+2*0)),
    row "fill" (q.site+5) "precondition" 2 all ready (required (q.cursor.root 1) (q.k+9+2*1)),
    row "fill" (q.site+5) "precondition" 3 all ready (required (q.cursor.root 2) (q.k+9+2*2))]

def Shape.returned (q : Shape) : Facts :=
  let s := q.cursor
  let y := Cross.someTest (s.base+1) true
  let z := Cross.someTest (s.base+1) false
  s.alloc ++ Chain.edges y z (Cross.unpack s.base ++ q.arg 0 ++ q.arg 1 ++ q.arg 2 ++
      s.restoreFacts ⟨0,1,2,0,0,0⟩) ++
    Chain.chooseRoot y z (s.root 0) (s.base+11) (s.base+13) ++
    Chain.chooseRoot y z (s.root 2) (s.base+12) (s.base+14)

def Shape.call (q : Shape) : Piece :=
  let d := q.loops.length
  let vs := q.names 6 ++ Multi.replies (q.site+5) .bytes ++
    [version 0 (d+1),version 2 (d+1),version 0 (d+2),version 2 (d+2)]
  ⟨⟨fun r => if r = 0 then q.k+19 else if r = 2 then q.k+20 else r,
      fun r => if r = 1 then 0 else d+2,q.k+21,q.site+6,2*d+7,1⟩,
    vs,q.returned,q.ranges⟩

def prepend (name : String) (site : Nat) (kind : String) (goal : E .prop) (facts : Facts)
    (p : Piece) : Piece :=
  let x : Decl := (name,.int)
  ⟨p.next,x::p.vars,facts ++ p.facts,fun vs hs =>
    row "fill" site kind 1 vs hs goal :: p.emit (vs ++ [x]) (hs ++ facts)⟩

def Shape.casts (q : Shape) (j : Nat) : Nat → Piece
  | 0 => q.call
  | n+1 =>
    let r := q.addr (q.ends.slot j)
    prepend ("x0_k" ++ toString j) (5*q.loops.length+q.ops.length+j) "overflow" (word 64 (.iv r))
      (castTo (q.k+j) r) (q.casts (j+1) n)

def Shape.opsBlock (q : Shape) (i : Nat) : List Op → Piece
  | [] => q.casts 0 6
  | o::xs => prepend ("x0_a" ++ toString i) (5*q.loops.length+i) o.kind (o.claim q)
      (SignedSlice.bind (q.offset+i) (o.term q)) (q.opsBlock (i+1) xs)

def Shape.nest (q : Shape) (d : Nat) : List Bool → Piece
  | [] => q.opsBlock 0 q.ops
  | b::bs => (q.cut d b).block (q.nest (d+1) bs)

def Shape.goals (q : Shape) : List Row :=
  Chain.helper ++ (q.nest 0 q.loops).emit q.inputs q.entry

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked true = true

end Makoto.S1.SignedTree
