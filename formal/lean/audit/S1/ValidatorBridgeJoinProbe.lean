import ValidatorBridgeJoinCases

/-! Emit the states as well as their joins. Rust reads exactly these
    inputs and compares every output field in list order. -/
open Makoto.S1 Schema ValidatorBridge.Flow
open Lean (Json toJson)
set_option autoImplicit false

private def sample (n : Nat) : ValidatorBridge.Flow.Init :=
  let b := n.testBit
  let a : Place := ⟨0,[]⟩
  let t : Place := ⟨1,[.Index 2,.Field 0]⟩
  let u : Place := ⟨1,[.Index 3,.Field 0]⟩
  let r : Place := ⟨2,[.Range 2 3]⟩
  let whole := [b 0,b 1] ++ if b 2 then [b 3] else []
  let maybe := [b 4,b 5] ++ if b 2 then [b 1] else []
  let holes := [(a,b 2),(t,b 3),(u,b 4),(r,b 5)] ++ if b 1 then [(t,!b 3)] else []
  let variants := [(u,if b 5 then 1 else 0)] ++ if b 3 then [(a,0),(a,0)] else []
  let lengths := [(t,2),(r,if b 4 then 3 else 4)] ++ if b 0 then [(t,3),(t,2)] else []
  ⟨whole,maybe,holes,variants,lengths⟩

private def projection : Proj → Json
  | .Index i => Json.mkObj [("Index",toJson i)]
  | .Range l r => Json.mkObj [("Range",toJson [l,r])]
  | .Variant i => Json.mkObj [("Variant",toJson i)]
  | .Field i => Json.mkObj [("Field",toJson i)]
  | .Deref => toJson "Deref"

private def pairs {α : Type} [Lean.ToJson α] (xs : List (Place × α)) := toJson (xs.map fun (p,z) =>
  Json.arr #[Json.mkObj [("local",toJson p.localId),("proj",toJson (p.proj.map projection))],toJson z])

private def line : Option ValidatorBridge.Flow.Init → String
  | none => "null"
  | some x => (Json.arr #[toJson x.whole,toJson x.maybe,
      pairs x.holes,pairs x.variants,pairs x.lengths]).compress

def main : IO Unit := do
  let states := none :: (List.range 64).map (fun n => some (sample n))
  for a in states do IO.println (line a)
  for a in states do
    for b in states do IO.println (line (ValidatorBridge.Flow.join a b))
