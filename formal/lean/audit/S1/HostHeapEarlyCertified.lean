import HostHeapEarlySound
import HostHeapForkPackage

/-! The checker derives a bound for each body by following all reachable
    static continuations. Supply those bounds to the package proof with
    the same source contracts as the joining-arm checker. -/
namespace Makoto.S1.HostReserve.StaticBox.Early
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Across (Bound sameLength)
variable {p : Schema.Program} {f : Func} {bytes : List UInt8} {n : Nat} {cost : Bound}

theorem supported (ok : measure p f n = some cost) : Fork.Supported p f cost := by
  obtain ⟨r,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨r,prepared (scanned p n) pass,rfl⟩

theorem fromBytes {obs : Obs} {a : HostBox.Request obs}
    (read : Raw.decodeAll bytes = some p) (index : p.fns[a.fid]? = some f)
    (ok : measure p f n = some cost) (args : Static.Admissible p f a.args)
    (time : cost.ticks ≤ a.budget.steps) (depth : cost.depth ≤ a.budget.depth)
    (fuel : 2*cost.ticks ≤ a.fuel+1) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ c store out, HostReserve.entry bytes a = .success out ∧ Fork.Success p f a cost c store out :=
  Fork.entryRoute read index (supported ok) args time depth fuel

def accepts (p : Schema.Program) (n : Nat) : Bool :=
  Bridge.declarations p && GateRaw.Drive.bodyless p &&
    p.fns.all fun f => f.body.isNone || (f.ensures.all (sameLength f) && (measure p f n).isSome)

def verify (bytes : List UInt8) (n : Nat) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  guard (accepts p n = true)
  return p

theorem certified [Raw.Full.Goal.Meaning] (ok : verify bytes n = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,accepts,Bool.and_eq_true] at ok
  obtain ⟨p,read,_,⟨⟨decl,hosts⟩,checked⟩,rfl⟩ := ok
  have all : Fork.Accepted p := by
    intro i f code idx fn
    have good := List.all_eq_true.mp checked f (List.mem_of_getElem? idx)
    simp only [fn,Option.isNone_some,Bool.false_or,Bool.and_eq_true,Option.isSome_iff_exists] at good
    obtain ⟨loans,cost,scanOk⟩ := good
    exact ⟨cost,supported scanOk,fun _ _ _ => .inr loans⟩
  have run := Fork.complete read decl hosts all
  exact ⟨Raw.uniqueAt read,fun k => ⟨run k,VC.Package.equivalent.mp (run k)⟩⟩

#print axioms supported
#print axioms fromBytes
#print axioms certified

end Makoto.S1.HostReserve.StaticBox.Early
