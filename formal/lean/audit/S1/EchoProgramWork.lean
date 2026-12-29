import EchoProgramBodies
import HostEchoMain
import HostEchoServeRows

/-! Join the projected worker and listener with every ordinary, host
    and paired question on exactly the same decoded program. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoProgram
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Bodies (p : Schema.Program) : Prop where
  table : Table p
  evidence : Evidence p
  parent : EchoMainRows.check p = true
  worker : ∃ f rows, EchoServeRows.Certificate p f rows
  settled : ∀ [m : Meaning], Follows p m → Settled p

def functions (bs : List UInt8) :=
  verify bs && (WindowRows.decode bs).any fun p =>
    shape p && EchoMainRows.check p && EchoServeRows.verify p

theorem bodies {bs : List UInt8} (ok : functions bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Bodies p := by
  simp only [functions,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨e,p,read,⟨size,parent⟩,service⟩ := ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  obtain ⟨q,same,proof⟩ := checked e
  have idp := (same p).mp ((uniqueAt decoded p).mpr rfl)
  subst q
  have entry := EchoMainRows.verified (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp parent).1).1
  have worker := EchoServeRows.verified service
  refine ⟨p,same,table size,proof,parent,worker,?_⟩
  intro m follows
  apply settle (table size) proof follows
  · obtain ⟨_,_,cert⟩ := worker
    exact host cert.fn cert.ordered cert.orderedValid
  · obtain ⟨_,_,fn,_,generated,_,_,_,valid⟩ := entry.main
    apply host fn generated
    intro g mem
    cases List.mem_singleton.mp mem
    exact valid

#print axioms bodies
end Makoto.S1.HostLive.StaticFlow.EchoProgram
