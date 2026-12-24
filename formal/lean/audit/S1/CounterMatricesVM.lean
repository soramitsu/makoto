import CounterMatrices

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

private def node (w : Nat) : J → Option (ScalarNodes.Node Row)
  | .arr [.str "atom",xs] => do
    let r ← arr number xs
    guard (r.length == w+1)
    return .atom (Prefix.rowOf r)
  | .arr [.str "const",.bool v] => some (.literal v)
  | .arr [.str "not",.nat x] => some (.neg x)
  | .arr [.str "and",.nat x,.nat y] => some (.binary .conj x y)
  | .arr [.str "or",.nat x,.nat y] => some (.binary .disj x y)
  | .arr [.str "iff",.nat x,.nat y] => some (.binary .equiv x y)
  | _ => none

private def hints (width : Nat) (cuts : List Nat) : Scheduler.Hints :=
  let opposite := fun marks =>
    match (Prefix.materialize Prefix.actual marks).reverse with
    | [] => false
    | r :: rs => rs.any fun q => decide (r 0 + q 0 < 0) &&
                          (List.range' 1 width).all (fun j => r j == -q j)
  ⟨opposite, fun i _ => cuts.contains i, fun _ => false⟩

private def verify (s : String) (p : J) (g : Evidence.Input) : Option Bool := do
  match s,p with
  | "direct",.arr [nodes,positive,.nat claim,cuts] =>
    let prob : Problem := ⟨← arr (node g.width) nodes, ← arr ordinal positive,claim⟩
    return direct prob g 200000 (hints g.width (← arr ordinal cuts))
  | "bounds",.arr [.nat i,.nat n,.bool strict]
  | "congruence",.arr [.nat i,.nat n,.bool strict] =>
    return bound i n strict && g.width == 0 && g.signed == [[[-1]]]
  | _,_ => none

private def one (r p : J) : Option Bool := do
  let .arr [.str label,.str kind,.str route,.nat width,branches] := r | none
  let selector ← match route with
    | "direct" => some EvidenceSource.Selector.direct
    | "bounds" => some .bounds
    | "congruence" => some .congruence
    | _ => none
  let signed ← arr (arr (arr number)) branches
  let g : Evidence.Input := ⟨label,kind,"",selector,width,signed⟩
  let yes ← verify route p g
  let zeros := signed.map fun m => m.map fun row => row.map fun _ => 0
  let bad ← verify route p { g with signed := zeros }
  let .arr [nodes,positive,.nat claim,cuts] := p | do
    let .arr [_,.nat n,_] := p | none
    let falseClaim ← verify route (.arr [.nat n,.nat n,.bool true]) g
    return yes && !bad && !falseClaim
  let .arr hs := positive | none
  let wrong := J.arr [nodes,.arr (.nat claim :: hs),.nat claim,cuts]
  -- A new root may be redundant for an already contradictory goal.
  -- An out-of-range claim must always fail the ordered graph check.
  let .arr graph := nodes | none
  let invalid ← verify route (.arr [nodes,positive,.nat graph.length,cuts]) g
  let conflict ← verify route wrong g
  return yes && !bad && !invalid &&
    (conflict == (signed == [[-1 :: List.replicate width 0]]))

private def load (path : System.FilePath) : IO (List J) := do
  let raw := (← IO.FS.readBinFile path).data.toList
  let some (.arr xs) := Verify.parse 256 raw | throw (IO.userError "invalid JSON")
  return xs

def main (args : List String) : IO Unit := do
  for name in args do
    let root : System.FilePath := name
    let rows ← load (root / "rows.json")
    let proofs ← load (root / "problems.json")
    unless rows.length == proofs.length do throw (IO.userError "wrong package length")
    for (r,i) in rows.zipIdx, p in proofs do
      unless one r p == some true do throw (IO.userError s!"disagreement at {i}")
    IO.println s!"{root.fileName.get!} {rows.length} derivations and controls passed"

