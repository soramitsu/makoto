
open Lean in
def checkCoreAxioms (entry : Name) (withLRAT : Bool) : Elab.Command.CommandElabM Unit := do
  let mut reflected := 0
  for ax in ← collectAxioms entry do
    if #[`propext, `Classical.choice, `Quot.sound].contains ax then continue
    let env ← getEnv
    let some (.axiomInfo info) := env.find? ax | throwError "unrecognized proof dependency {ax}"
    let lhs := info.type.getAppArgs
    unless withLRAT && info.type.isAppOfArity ``Eq 3 &&
        lhs[0]!.isConstOf ``Bool && lhs[2]!.isConstOf ``Bool.true &&
        lhs[1]!.isAppOfArity ``Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
        ax.toString.startsWith (entry.toString ++ "._native.bv_decide.ax_") do
      throwError "unexpected axiom {ax} for {entry}"
    reflected := reflected + 1
  unless reflected == (if withLRAT then 1 else 0) do throwError "unexpected LRAT reflection count"
