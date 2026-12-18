import LifetimeProgram

/-!
A valid Word address by itself says nothing about the lifetime of its
storage. Require separation from the original capacity ranges and
show that final comparison and tuple stores preserve the post-free
memory at every such address. This is a footprint statement. It makes
no read of released bytes and supplies no ownership or erasure claim.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

open DeltaStream (Report)
attribute [local irreducible] Bridge.execute Bridge.normal Bridge.Exit.run

structure Output (x : Regs) (v : Vectors) (b : Bases) : Prop where
  valid : RecordMemory.Valid (x 8)
  frame : (Region.mk (Bridge.Init.sp x) 768).separate (totalsArea (x 8))
  apart : ∀ c, c < 8 → (allocation v b c).separate (totalsArea (x 8))

private def byteAt (m : Memory) (p v : Word) : Memory :=
  fun q => if q.toNat = p.toNat then some (lane v 0) else m q

variable {x y : Regs} {m initial post : Memory} {v : Vectors} {b : Bases} {o : Report}
  {f : Primitive} {e : Bridge.Environment} {g : Generator.State} {slot : Refill.Slot}

theorem outside (l : Bridge.Layout (y 31) v b) (m : Memory)
    (c : Nat) (hc : c < 8) (q : Word) (hit : (allocation v b c).contains q) :
    stores y m q = m q := by
  have below := l.away c hc
  have lo : (b c).toNat ≤ q.toNat := hit.1
  have hi : q.toNat < (allocation v b c).stop := hit.2
  have shape : stores y m =
      byteAt (write64 (byteAt (write64 m (offset (y 31) 224) (y 28)) (offset (y 31) 232)
        (y 19)) (offset (y 31) 416) (y 25)) (offset (y 31) 424) 0 := rfl
  rw [shape,byteAt,l.position (by decide),if_neg (by omega),
    write64,l.position (by decide),if_neg (by omega),
    byteAt,l.position (by decide),if_neg (by omega),
    write64,l.position (by decide),if_neg (by omega)]

theorem footprint (h : Bridge.Opening x initial m v b) (out : Output x v b)
    (free : External f (Bridge.Init.sp x) (owned v b)) (aligned : e.slide.toNat % 4096 = 0)
    (ran : Bridge.execute (Bridge.Init.sp x) e g slot (x 0) (x 1).toNat m = some (o,post))
    (success : o.code = 0) :
    ∃ r z, call e.slide f x o post = some (r,owned v b) ∧
      timed x m e g slot f = some (o,owned v b,some z) ∧ Bridge.Delivered x z o.totals ∧
      (∀ c, c < 8 → ∀ q, (allocation v b c).contains q → z.mem q = r.cpu.mem q) := by
  obtain ⟨r,done,ok,_,_,drop⟩ := cleanup h free aligned ran
  obtain ⟨z,normal,delivered⟩ := Bridge.success h ok out.valid out.frame ran success
  rw [normal] at done
  refine ⟨r,z,drop,done,delivered,?_⟩
  obtain ⟨a,n,w,loop,state,held,_,_,_⟩ := Bridge.path h e g slot (fun _ => 0)
  cases Option.some.inj (loop.symm.trans ran)
  have sp : r.cpu.x 31 = Bridge.Init.sp x := ok.bank 31 (by decide)
  have dst : r.cpu.x 20 = x 8 := ok.bank 20 (by decide)
  have saves : Bridge.Saves (Bridge.Init.sp x) (Bridge.Init.start x initial)
      (stores r.cpu.x r.cpu.mem) := by
    intro i hi
    exact (ok.saved i hi).trans ((held (672+i) (by omega) (by omega)).trans (h.saved i hi))
  obtain ⟨z',exec,_,_,_,_,_,clean⟩ := Bridge.Exit.result state initial out.valid out.frame
    sp dst ok.ledger saves
  rw [Bridge.observed h (after r) e g slot ran] at normal
  unfold Bridge.returnTo at normal
  dsimp only [after] at normal exec clean
  split at normal
  · cases Option.some.inj (exec.symm.trans normal)
    have l := Bridge.Init.layout x h.room h.aligned h.away
    have layout : Bridge.Layout (r.cpu.x 31) v b := sp.symm ▸ l
    intro c hc q hit
    exact (clean q (Capture.away (out.apart c hc) hit)).trans (outside layout _ c hc q hit)
  · cases normal

#print axioms outside
#print axioms footprint
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
