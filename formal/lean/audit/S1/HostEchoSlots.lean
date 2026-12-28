import HostEchoReserve
import HostEchoDeclarations

/-! Quote the exact execution boundary. Each listed function meets the
    package predicates at every allocation cursor. The other bodies retain
    their checked source questions, with no assertion of whole-package
    execution by the ordinary machine. -/
namespace Makoto.S1.HostReserve.VC.Package.Echo
open Schema Raw.Full Raw.Full.Goal HostLive HostLive.StaticFlow
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def slots : List Nat := [5,8,9] ++ EchoSelection.slots

def ready (p : Schema.Program) : Bool :=
  Subset.check p EchoSelection.slots.contains && Machine.VC.NoHostBodies p &&
    Bridge.declarations p && p.fns[5]?.any EchoReserve.contracts &&
    p.fns[8]?.any EchoReserve.contracts && p.fns[9]?.any EchoReserve.contracts &&
    p.fns[17]?.any (fun g => g.requires.isEmpty)

theorem selected [m : Meaning] {p : Schema.Program} (work : EchoProgram.Release p)
    (ok : ready p = true) (eqs : Follows p m) (next : Nat) (i : Nat) (inside : i ∈ slots) :
    slot goals p next i ∧ slot Bound.verified p next i := by
  simp only [ready,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨checked,hosts⟩,heap⟩,send⟩,listen⟩,limit⟩,parser⟩ := ok
  have base := work.program.evidence
  suffices proof : slot goals p next i from ⟨proof,slotIff.mp proof⟩
  simp only [slots,List.cons_append,List.nil_append,List.mem_cons] at inside
  rcases inside with rfl|rfl|rfl|rest
  · exact EchoReserve.reserve heap (EchoReserve.sender base send) next
  · exact EchoReserve.reserve heap (EchoReserve.reader base.ports eqs base.ports.listen listen parser) next
  · exact EchoReserve.reserve heap (EchoReserve.reader base.ports eqs base.ports.limit limit parser) next
  · exact subsetSlot checked (base.typed eqs) hosts heap (List.contains_iff_mem.mpr rest)

def verify (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoModel.decode bs
  guard (EchoProgram.release bs && ready p)
  return p

theorem verified {p : Schema.Program} {bs : List UInt8} (ok : verify bs = some p) :
    (∀ q,Raw.Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧ ¬Certified bs p ∧
    (∃ m,Follows p m) ∧ ∀ m, Follows p m →
      @TranscriptDeclarations m p ∧ ∀ next i, i ∈ slots →
        @slot m goals p next i ∧ @slot m Bound.verified p next i := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨r,read,_,⟨made,checked⟩,eq⟩ := ok
  subst r
  have decoded : Raw.decodeAll bs = some p := by
    simpa only [EchoModel.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  obtain ⟨q,same,work,decl,reject⟩ := release made
  have id := (same p).mp ((Raw.uniqueAt decoded p).mpr rfl)
  subst q
  exact ⟨same,work,reject,work.program.evidence.model,
    fun m law => ⟨decl m law,selected work checked law⟩⟩

end Makoto.S1.HostReserve.VC.Package.Echo
