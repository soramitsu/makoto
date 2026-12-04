import audit.NativeProof.RuntimeTrace

/-! A projection for distinguishing complete typed programs. Equality implies
equality of every projection even where a projection omits other fields. -/
namespace NativeProof.CoreMemory
open TypeErasure RuntimeTrace

private def operand : TOp → Nat
  | .copy i => 3*i
  | .bool b => if b then 4 else 1
  | .number _ n => 3*n+2

private def argument : TArg → Nat
  | .value x => 3*operand x
  | .shared i => 3*i+1
  | .mutable i => 3*i+2

private def observation : Nat → List TStmt → List Nat
  | 0, _ => []
  | d+1, ss => ss.flatMap fun s => match s with
    | .letv _ (.binary op x y) =>
      let tag := match op with | .add => 0 | .sub => 1 | .gt => 2 | _ => 3
      [0,tag,operand x,operand y]
    | .branch c a b => [1,operand c] ++ observation d a ++ observation d b
    | .loop a c b => [2,operand c] ++ observation d a ++ observation d b
    | .call _ f args => [3,f] ++ args.map argument
    | _ => []

def inspect (p : Program) (id : Nat) : Option (List Nat) :=
  (p id).map fun f => observation 16 f.body

theorem different {p q : Program} {id : Nat} (h : inspect p id ≠ inspect q id) : p ≠ q :=
  fun same => h (congrArg (fun program => inspect program id) same)

end NativeProof.CoreMemory
