import Aggregate

/-! A structural exclusion, independent of the availability of any
    witness. Every ordinary declaration must pass the source interface
    filter even when it is unreachable from the entry point. -/
namespace Makoto.S1.Aggregate
set_option autoImplicit false

private theorem member {X Y : Type} {parse : X → Option Y} {xs : List X} {ys : List Y}
    (ok : xs.mapM parse = some ys) (x : X) (mem : x ∈ xs) : ∃ y, parse x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons v vs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨y,seen,rest,read,_⟩ := ok
    rcases List.mem_cons.mp mem with rfl|more
    · exact ⟨_,seen⟩
    · exact ih read more

theorem ordinary {p : Schema.Program} {r : Generated} {i : Nat} {f : Schema.Func}
    (ok : generate p = some r) (ge : 5 ≤ i) (seen : p.fns[i]? = some f) : user f = true := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,parsed,_⟩ := ok
  obtain ⟨_,good⟩ := member parsed (f,i) (List.mem_zipIdx_iff_getElem?.mpr seen)
  dsimp only at good
  rw [item,if_neg (Nat.not_lt.mpr ge)] at good
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp good
  obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp rest
  simpa [guard] using yes

#print axioms ordinary
end Makoto.S1.Aggregate

namespace Makoto.S1.CoreVC.Native.Extended
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

theorem unsupported {p : Schema.Program} {i : Nat} {f : Schema.Func}
    {pkg : Published.Package} (read : OpenLoans.Decoded pkg p) (route : aggregates p = true)
    (ge : 5 ≤ i) (seen : p.fns[i]? = some f) (bad : Aggregate.user f = false)
    (n : Nat) (k : OpenLoans.Model) (prelude : List UInt8) :
    check n k prelude pkg = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have guarantee := (sound ok).2 p read
  rw [Guarantees,if_pos route] at guarantee
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,generated,_⟩,_⟩ := guarantee
  rw [Aggregate.ordinary generated ge seen] at bad
  contradiction

#print axioms unsupported
end Makoto.S1.CoreVC.Native.Extended
