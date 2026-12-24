import CounterMatrixSource

open NativeProof Makoto.S1 CoreVC.Native CoreJson Counter Counter.Matrices

private def number : J → Option Int
  | .str s => s.toInt?
  | _ => none

private def ordinal : J → Option Nat
  | .nat n => some n
  | _ => none

private def arr {α : Type} (f : J → Option α) : J → Option (List α)
  | .arr xs => xs.mapM f
  | _ => none

private def hints (width : Nat) (cuts : List Nat) : Scheduler.Hints :=
  let opposite := fun marks =>
    match (Prefix.materialize Prefix.actual marks).reverse with
    | [] => false
    | r :: rs => rs.any fun q => decide (r 0 + q 0 < 0) &&
                          (List.range' 1 width).all (fun j => r j == -q j)
  ⟨opposite, fun i _ => cuts.contains i, fun _ => false⟩

private def test (r p j : J) (base : EvidenceReplay.Bytes) (rc : Receipt) : Option String := do
  let .arr [.str name,.str cls,.str route,.nat width,branches] := r | none
  let s := ""
  let .arr ts ← field j "carriers" | none
  let .arr ps ← field j "hyps" | none
  let q ← field j "claim"
  let .bool prep ← field j "prepared" | none
  let selector ← match route with
    | "direct" => some EvidenceSource.Selector.direct
    | "bounds" => some .bounds
    | "congruence" => some .congruence
    | _ => none
  let signed ← arr (arr (arr number)) branches
  let g : Evidence.Input := ⟨name,cls,s,selector,width,signed⟩
  if g.field != prep || !Evidence.one base g rc then return "receipt"
  if route != "direct" then
    let (i,n,strict) ← Source.boundAt (route == "congruence") ps q
    if !bound i n strict || signed != [[[-1]]] || width != 0 then return "bounds"
    if (Source.boundAt (route == "congruence") [] q).isSome then return "missing facts"
    return "ok"
  let .arr [_,_,_,cuts] := p | none
  let h := hints ts.length (← arr ordinal cuts)
  let src ← Source.project ts ps q prep
  if !Source.replay src h g rc then
    let some (w,rs) := Source.translated src h | return "translation"
    let computed := rs.map (List.map (encode w))
    if w != width || signed != computed then
      return s!"row mismatch {width} {w} {signed.map List.length} {computed.map List.length}"
    return "evidence"
  let bad := {src with claim := RawGround.Raw.infixOp .lt (.int 0) (.int 0), hyps := []}
  if Source.replay bad h g rc then return "accepted altered assertion"
  return "ok"

private def octets (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

private def load (path : System.FilePath) : IO J := do
  let some tree := Verify.parse 256 (← octets path) | throw (IO.userError s!"invalid JSON {path}")
  return tree

def main (args : List String) : IO Unit := do
  let [out,dispatch] := args.map System.FilePath.mk | throw (IO.userError "expected paths")
  for pkg in ["combined","nested","release"] do
    let root := dispatch / (if pkg == "release" then "canonical/release" else pkg)
    let doc ← load (root / "arith.ofuda")
    let some header := Aggregate.header doc | throw (IO.userError "bad index")
    let keys := (← (root/"arith.evidence").readDir).toList.map (·.fileName)
    let fs ← keys.mergeSort.mapM fun (name : String) => do
      return (name,← octets (root/"arith.evidence"/name))
    let some rs := Published.attach fs header.rows | throw (IO.userError "missing receipt")
    let .arr goals ← load (out / pkg / "trees.json") | throw (IO.userError "missing goals")
    let .arr matrices ← load (out / pkg / "rows.json") | throw (IO.userError "matrices")
    let .arr proofs ← load (out / pkg / "problems.json") | throw (IO.userError "proofs")
    unless goals.length == rs.length && proofs.length == rs.length && matrices.length == rs.length do
      throw (IO.userError "length")
    for (g,i) in goals.zipIdx, m in matrices, p in proofs, rc in rs do
      let result := (test m p g header.base rc).getD "syntax"
      unless result == "ok" do throw (IO.userError s!"{pkg} {i} {result}")
    IO.println s!"{pkg} {rs.length} original trees, receipts and controls passed"
