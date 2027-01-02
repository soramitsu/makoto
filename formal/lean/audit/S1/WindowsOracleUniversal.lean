import WindowsOracleReplay

/-! A single acceptance covers all seeds, arbitrary allocation
    oracles and all starting positions in each oracle. The proof
    tracks the checked frame at each cut on both cursors. -/
namespace Makoto.S1.Cooperative.Network.Draws
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {s : System C V} {data : Inputs V}
    {fuel : Nat} {leaves : List (Leaf C V)}

def Covers (p : Schema.Program) (entry : Nat) (b : Raw.Budget) (c : Codes V)
    (fuel : Nat) (data : Inputs V) (leaves : List (Leaf Raw.Window V)) :=
  ∀ (seed : Seed) (alloc : Nat → Bool) (n : Nat),
    let startAt := initial Raw.machine p entry seed (V := V)
    let sourceAt := initial Raw.source p entry seed (V := V)
    ∃ z xs, erase z ∈ leaves ∧
      play Raw.machine p b c fuel data startAt alloc n = some z ∧
      play Raw.source p b c fuel data sourceAt alloc n = some (sourceLeaf Raw.machine z) ∧
      Explore.CheckedRun Raw.machine p b c entry seed z.order xs z.state ∧
      Explore.CheckedRun Raw.source p b c entry seed z.order xs (observe Raw.machine z.state) ∧
      z.bits = List.ofFn (fun i : Fin z.bits.length => alloc (n+i.val)) ∧
      draws Raw.machine p b c startAt xs = z.bits.length ∧
      z.bits.length ≤ z.order.length ∧ z.order.length ≤ fuel ∧
      ∀ other start, (∀ i, i < z.bits.length → alloc (n+i) = other (start+i)) →
        play Raw.machine p b c fuel data startAt other start = some z ∧
        play Raw.source p b c fuel data sourceAt other start = some (sourceLeaf Raw.machine z)

variable {bs : List UInt8} {depth i : Nat} {out : List (Leaf Raw.Window V)}

theorem covers (scan : Registry.check bs depth i = some p)
    (ok : tree Raw.machine p b c fuel data (initial Raw.machine p i 0) = some out) :
    Covers p i b c fuel data out := by
  intro seed alloc n
  obtain ⟨z,done,mem⟩ := coverage (cur := Raw.machine) (s := initial Raw.machine p i seed)
    (fuel := fuel) (data := data) (p := p) (b := b) (c := c) ok alloc n
  obtain ⟨xs,path,used⟩ := replay done
  have alt := path.source
  have src := sourcePlay done
  rw [start] at alt src
  obtain ⟨bits,cnt,paid⟩ := play_reads done
  exact ⟨z,xs,mem,done,src,Explore.checkedRun scan path,Explore.checkedRun scan alt,
    bits,used,cnt,paid,fun _ _ agree => ⟨play_prefix done agree,play_prefix src agree⟩⟩

theorem universal (ok : verify bs depth b c fuel data = some out) :
    ∃ p entry, (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
      Registry.check bs depth entry = some p ∧ Covers p entry b c fuel data out := by
  unfold verify at ok
  cases dec : Raw.decodeAll bs with
  | none => simp [dec] at ok
  | some p =>
    cases root : p.entry with
    | none => simp [dec,root] at ok
    | some i =>
      cases ready : (Registry.checks p depth && Registry.defined p i) with
      | false => simp only [dec,root,Option.bind_eq_bind,Option.bind_some,ready] at ok; contradiction
      | true =>
        have scan : Registry.check bs depth i = some p := by
          simp only [Registry.check,dec,Option.bind_eq_bind,Option.bind_some,ready]; rfl
        simp only [dec,root,Option.bind_eq_bind,Option.bind_some,ready] at ok
        exact ⟨p,i,Raw.uniqueAt dec,root,scan,covers scan ok⟩

#print axioms covers
#print axioms universal
end Makoto.S1.Cooperative.Network.Draws
