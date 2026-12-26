import HostSite
import HostOperands
import HostWrite

/-! Existing call-site checks supply the target declarations for a
    typed write. A second call can reuse the buffer and the temporary. -/
namespace Makoto.S1.HostLive
set_option autoImplicit false

variable {p : Schema.Program} {f : Schema.Func} {s out : Raw.Full.Store} {k : Schema.StmtKind}
  {site : Site} {t : Host.State}

theorem priorBuffer (ready : Ready p f s k (readArg p f s) site) {j : Nat}
    (slot : site.slot = some j) : ByteLocal f s j site.old := by
  obtain ⟨args,_,ok,_⟩ := ready.arguments
  have sel := ready.output
  rw [slot] at sel
  obtain ⟨_,_,got⟩ := fromActuals ok sel
  exact (readBufferLocal got).2

/-- Preservation holds on every admitted status, including an error
    that replaced bytes in the writable buffer. -/
theorem typedAfter (ready : Ready p f s k (readArg p f s) site)
    (wrote : Written s site.dst site.slot site.old t out)
    (shape : Raw.Full.typed p f s = true) : Raw.Full.typed p f out = true := by
  apply wrote.typed shape
  · intro d decl
    have ok := ready.destination
    simp only [resultSlot,decl,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.2
  · intro j d slot loc
    obtain ⟨_,_,d',decl,_,ty⟩ := priorBuffer ready slot
    rw [loc] at decl
    cases decl
    exact ty

/-- The writable byte local can be read again at the same length. -/
theorem bufferAfter (ready : Ready p f s k (readArg p f s) site)
    (wrote : Written s site.dst site.slot site.old t out)
    {j : Nat} (slot : site.slot = some j) : ByteLocal f out j t.buf := by
  obtain ⟨_,limit,d,decl,ghost,ty⟩ := priorBuffer ready slot
  exact ⟨wrote.buffer j slot,by rwa [wrote.bufferLength],d,decl,ghost,by rwa [wrote.bufferLength]⟩

theorem availableAfter {dst : Nat} {slot : Option Nat} {old : Host.Bytes}
    (wrote : Written s dst slot old t out) : available out dst = true := by
  simp [available,wrote.status,Raw.Full.number]

#print axioms typedAfter
#print axioms bufferAfter
#print axioms availableAfter
end Makoto.S1.HostLive
