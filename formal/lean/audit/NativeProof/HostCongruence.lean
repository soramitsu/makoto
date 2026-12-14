import Makoto.V2
import audit.NativeProof.AxiomCheck

/-! Semantic steps behind makoto-linear/4-host-equality/1 and
makoto-linear/4-crypto-equality/1. The verifier
must obtain the aliases and guarded equations from the original premises.
The result holds for every interpretation of the host functions. -/
namespace NativeProof.HostCongruence

open Makoto.V2

theorem whole (old written : List Int) (hi : Int)
    (width : hi = Makoto.Seq.len old) :
    list_splice old 0 hi written = written := by
  subst hi
  simp [list_splice, Makoto.Seq.len]

theorem observed (f : List Int → List Int)
    (old key written post output : List Int) (hi : Int) (window success : Prop)
    (write : window → post = list_splice old 0 hi written)
    (value : success → written = f key) (alias : output = post)
    (width : hi = Makoto.Seq.len old) (g : window) (ok : success) :
    output = f key := by
  rw [alias, write g, whole old written hi width, value ok]

theorem public_equal
    (ka kb a b wa wb ca cb oa ob : List Int) (ha hb ra rb : Int) (ga gb : Prop)
    (key : ka = kb)
    (first : ga → ca = list_splice a 0 ha wa)
    (second : gb → cb = list_splice b 0 hb wb)
    (va : 0 ≤ ra → wa = Host.os_x25519_public ka)
    (vb : 0 ≤ rb → wb = Host.os_x25519_public kb)
    (outA : oa = ca) (outB : ob = cb)
    (guards : ha = Makoto.Seq.len a ∧ ga ∧ 0 ≤ ra ∧
      hb = Makoto.Seq.len b ∧ gb ∧ 0 ≤ rb) :
    oa = ob := by
  obtain ⟨widthA, gA, okA, widthB, gB, okB⟩ := guards
  rw [observed _ _ _ _ _ _ _ _ _ first va outA widthA gA okA,
      observed _ _ _ _ _ _ _ _ _ second vb outB widthB gB okB, key]

-- The input is the complete tuple of one operation. Its type can include
-- both byte sequences and integer counts. Both guards still have to hold.
theorem tuple_equal {α : Type} (f : α → List Int) (x y : α)
    (a b wa wb oa ob : List Int) (ha hb ra rb : Int) (ga gb : Prop)
    (same : x = y)
    (first : ga → oa = list_splice a 0 ha wa)
    (second : gb → ob = list_splice b 0 hb wb)
    (va : 0 ≤ ra → wa = f x) (vb : 0 ≤ rb → wb = f y)
    (guards : ha = Makoto.Seq.len a ∧ ga ∧ 0 ≤ ra ∧
      hb = Makoto.Seq.len b ∧ gb ∧ 0 ≤ rb) :
    oa = ob := by
  obtain ⟨widthA, gA, okA, widthB, gB, okB⟩ := guards
  rw [first gA, second gB, whole a wa ha widthA, whole b wb hb widthB,
      va okA, vb okB, same]

-- Keeping the count in the tuple is essential even for equal truncated
-- byte inputs. Unused capacity is absent from the signing observation.
theorem signing_inputs (key msg msg' dst aug : List Int) (n : Int)
    (same : Makoto.Seq.subrange msg 0 n = Makoto.Seq.subrange msg' 0 n) :
    Host.os_bls_sign key (Makoto.Seq.subrange msg 0 n) n dst aug =
    Host.os_bls_sign key (Makoto.Seq.subrange msg' 0 n) n dst aug := by
  rw [same]

theorem lookup_equal (sa sb ka kb : List Int) (a b : Int) (ga gb : Prop)
    (snap : sa = sb) (key : ka = kb)
    (first : ga → a = Env.lookup sa ka) (second : gb → b = Env.lookup sb kb)
    (conditions : ga ∧ gb) : a = b := by
  rw [first conditions.1, second conditions.2, snap, key]

-- A common prefix does not determine the contents beyond the window.
theorem distinct_tails :
    list_splice [0,1] 0 1 [7] ≠ list_splice [0,2] 0 1 [7] := by decide

-- When only one call succeeds the other write remains unconstrained.
theorem failed_call :
    ∃ (f : List Int → List Int) (k a b : List Int),
      (0 ≤ (32 : Int) → a = f k) ∧ (0 ≤ (-1 : Int) → b = f k) ∧ a ≠ b := by
  exact ⟨id, [0], [0], [1], fun _ => rfl, by simp, by decide⟩

end NativeProof.HostCongruence

run_cmd
  for name in [`NativeProof.HostCongruence.whole, `NativeProof.HostCongruence.observed,
      `NativeProof.HostCongruence.tuple_equal, `NativeProof.HostCongruence.signing_inputs,
      `NativeProof.HostCongruence.public_equal, `NativeProof.HostCongruence.lookup_equal,
      `NativeProof.HostCongruence.distinct_tails, `NativeProof.HostCongruence.failed_call] do
    checkNativeProofAxioms name
