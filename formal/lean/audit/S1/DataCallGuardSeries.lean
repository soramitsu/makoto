import DataCallGuardChain
import DataCallGuardSwap
import DataCallGuardInput

/-! Exercise a single comparison across heap, input and output calls,
    interleaving local computations. Each call keeps its own site. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Series
open Schema Goal
open Exchange (span swap)
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536

def printer : Func :=
  ⟨⟨"@builtin","print_bool"⟩,true,false,false,false,[],[⟨0,.Value⟩],.Unit,
   [⟨.Source "x" 0,.Bool,false,false,span⟩],[],[],none,[],[.Io],none,some .PrintBool,false,span⟩

def reader : Func :=
  ⟨⟨"@builtin","read_byte"⟩,true,false,false,false,[],[],byteType,[],[],[],none,[],[.Io],
    none,some .ReadByte,false,⟨4294967295,0,0⟩⟩

def program (positive : Bool) (arm : Block) : Program :=
  let mode := if positive then Swap.Variant.correct else .negated
  let f := Swap.caller mode
  let branch := if positive then StmtKind.If (.Copy 5) arm [] else .If (.Copy 5) [] arm
  let code := (Swap.body mode).take 3 ++
    [⟨branch,3,span⟩,⟨.Return none,4+arm.length,span⟩]
  let temp : LocalDecl := ⟨.Temp 4,byteType,false,false,span⟩
  let caller := {f with body := some code,locals := f.locals ++ [temp],effects := [.Io]}
  ⟨"sample",["main.mkt"],[],[],[],[],[swap,caller,printer,reader],[],none⟩

def round (n : Nat) : Block :=
  let site := 4 + 4*n
  [{Swap.call with site}, {Swap.intervening with site := site+1},
   ⟨.Call none (.Fn 2) [.Value (.Copy 6)] [],site+2,span⟩,
   ⟨.Call (some 7) (.Fn 3) [] [],site+3,span⟩]

def series (n : Nat) : Block := (List.range n).flatMap round

def wire (positive : Bool) (arm : Block) : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode (program positive arm)) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

def between (k : Nat) (dst : Option Nat) (xs : List Arg) : Block :=
  [Swap.call,⟨.Call dst (.Fn k) xs [],5,span⟩,{Swap.call with site := 6}]

/-- Three swaps interleaved with three outputs and three byte reads.
    The false arm of equality supplies all three separation facts. -/
theorem accepted :
    checkedCore (wire false (series 3)) 8 = some (program false (series 3)) := by evaluate

theorem prepared :
    (∀ q, Represents (wire false (series 3)) q ↔ q = program false (series 3)) ∧
    Prepared (program false (series 3)) := prepareAll accepted

/-- A destination, a move, a mutable-loan root and an unknown target
    each stop propagation. Reading through an index does not. -/
theorem barriers :
    let p := program true (series 2)
    protects p 3 4 none 0 Swap.loans = true ∧
    protects p 3 4 (some 3) 3 [] = false ∧
    protects p 3 4 (some 4) 3 [] = false ∧
    protects p 3 4 none 0 [.Value (.Move 3)] = false ∧
    protects p 3 4 none 0 [.Mut ⟨4,[]⟩] = false ∧
    protects p 3 4 none 4 [] = false := by decide

#print axioms accepted
#print axioms prepared
#print axioms barriers
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Series
