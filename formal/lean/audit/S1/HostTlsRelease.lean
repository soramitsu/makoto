import HostTlsCalls
import HostTlsSize
import HostTlsExamples
import HostTlsMainRows

/-! Bind all TLS questions and the four non-entry function proofs
    to one decoded program. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsCalls
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program}

def release (p : Schema.Program) :=
  verify p && TlsSize.verify p && TlsExamples.verify p && TlsMainRows.verify p

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any release

structure Release (p : Schema.Program) extends Bundle p where
  examples : TlsExamples.Examples p
  main : ∃ f code rows, TlsMainRows.Caller p f code rows
  size : TlsSize.verify p = true

theorem released (ok : release p = true) : Release p := by
  simp only [release,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨checked,size⟩,examples⟩,main⟩ := ok
  exact ⟨verified checked,TlsExamples.verified examples,TlsMainRows.verified main,size⟩

theorem helpers [Meaning] (pass : Release p) :
    TlsCover.Result p 5 ∧ TlsCover.Result p 6 ∧ TlsCover.Result p 7 ∧ TlsCover.Result p 8 :=
  ⟨TlsSize.runs pass.size pass.cover pass.tls,credential pass.toBundle,upgrade pass.toBundle,
    serve pass.toBundle⟩

theorem certified {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Release p ∧
      ∀ [m : Meaning], @TlsCover.Result m p 5 ∧ @TlsCover.Result m p 6 ∧
        @TlsCover.Result m p 7 ∧ @TlsCover.Result m p 8 := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,uniqueAt decoded,released pass,fun {_} => helpers (released pass)⟩

#print axioms helpers
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.TlsCalls
