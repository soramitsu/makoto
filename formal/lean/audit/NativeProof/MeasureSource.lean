-- Generated from Ukehi's descent_claim, conj_keep and disj.
namespace NativeProof.Measure

def grouped (empty : Prop) (op : Prop → Prop → Prop) (parts : List Prop) : Prop :=
  match parts.reverse with
  | [] => empty
  | last :: more => more.foldl (fun acc t => op t acc) last

def claim (n : Nat) (new old : Nat → Int) : Prop :=
  grouped False Or ((List.range n).map fun j =>
    grouped True And (((List.range j).map fun k => new k = old k) ++
      [(0 : Int) ≤ old j, new j < old j]))

end NativeProof.Measure
