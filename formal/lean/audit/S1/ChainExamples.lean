import ChainRun

/-! The second call reads the first call's destination. Its own
destination was the first call's box sink. Distinct grants are observable
even at a common counter, and in consecutive rounds at a common site. -/
namespace Makoto.S1.Chain.Controls
set_option maxHeartbeats 2400000

private def program (form : Dynamic.Form) : Shape :=
  ⟨2,3,4,form,[⟨0,1,2,2,3,4⟩,⟨2,0,1,4,2,3⟩],2,3,4⟩

private def values (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => values [1,2]
  | 1 => values [3,4,5]
  | _ => values [6,7,8,9]

private def tripleOut (xs ys zs : List Int) :=
  some (Value.array (values xs),Value.array (values ys),Value.array (values zs))

private def observe (form : Dynamic.Form) (i fuel : Nat) (grants : Grants) :
    Option (Value × Value × Value) := do
  let t ← (program form).run grants (initial input i 9) fuel
  let dst := start form
  guard ((t dst).isNone && (t (dst+1)).isNone && (t (dst+8)).isNone && (t (dst+9)).isNone)
  return (← t 0,← t 1,← t 2)

theorem assignments :
    observe (.branch 2) 0 1 (fun _ _ => true) = tripleOut [3,2] [9,4,5] [3,7,8,9] ∧
    observe (.branch 2) 0 1 (fun _ site => site == 2) = tripleOut [3,2] [3,4,5] [9,7,8,9] ∧
    observe (.branch 2) 0 1 (fun _ site => site == 8) = tripleOut [1,2] [9,4,5] [1,7,8,9] ∧
    observe (.branch 2) 0 1 (fun _ _ => false) = tripleOut [1,2] [3,4,5] [6,7,8,9] ∧
    observe (.branch 2) 2 3 (fun _ _ => true) = tripleOut [1,2] [3,4,5] [6,7,8,9] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def alternate (first : Nat) : Grants :=
  fun k site => if k == 0 then site == first+6 else site == first

theorem transfer :
    observe (.loop 2 2 1) 2 3 (alternate 5) = tripleOut [1,4] [9,4,5] [1,9,8,9] ∧
    observe (.recur 2 1) 2 3 (alternate 3) = tripleOut [1,4] [9,4,5] [1,9,8,9] ∧
    observe (.loop 2 2 1) 2 2 (alternate 5) = none ∧
    observe (.recur 2 1) 2 2 (alternate 3) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Makoto.S1.Chain.Controls
