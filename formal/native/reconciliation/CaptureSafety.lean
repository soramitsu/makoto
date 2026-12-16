import CaptureDriver

/-!
Frame and input preservation for both observed exits. The model
covers the projected column builder and first timing arm, with the
allocator and intervening calls abstracted.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
attribute [local irreducible] ClosureFrame.output

def finalMemory : Physical.Verdict.Exit → Memory
  | .ok ret => ret.mem
  | .assertion _ _ _ _ memory => memory

def restores (s lr : Word) : Physical.Verdict.Exit → Prop
  | .ok ret => ret.target = lr ∧ ret.lr = lr ∧ ret.sp = s
  | .assertion .. => True

variable {s p : Word} {b : Bases} {m : Memory} {rs : List Receipt}

private theorem locations (space : Space s) {q : Word} (out : ¬(arena s).contains q)
    (x : Regs) (lr : Word) :
    ¬(View480.space (incoming x s lr)).contains q ∧
    ¬(totalsArea (incoming x s lr 8)).contains q := by
  obtain ⟨lo,hi⟩ := below space
  have range : ¬((s-480).toNat ≤ q.toNat ∧ q.toNat < (arena s).stop) := out
  have dest : (destination s).toNat = s.toNat + 1008 := place space (by decide)
  change ¬((s-480).toNat ≤ q.toNat ∧ q.toNat < (s-480).toNat + 480) ∧
    ¬((destination s).toNat ≤ q.toNat ∧ q.toNat < (destination s).toNat + 96)
  omega

private theorem resultSafe {post : Memory} {actual : Option Physical.Verdict.Exit}
    {rows : List Row} {expected : Option Totals} {slide : Word}
    (x : Regs) (space : Space s) (same : Stable m post s b)
    (result : Physical.Verdict.Result (incoming x s (slide+Code.linked.resume)) post rows
      Image.first Image.panic slide actual expected) :
    ∃ e, actual = some e ∧ Stable m (finalMemory e) s b ∧
      restores s (slide+Code.linked.resume) e := by
  cases expected with
  | none =>
    unfold Physical.Verdict.Result at result
    obtain ⟨last,exit,_,safe⟩ := result
    refine ⟨_,exit,?_,trivial⟩
    intro q out away
    exact (safe q (locations space out x (slide + Code.linked.resume)).1).trans (same q out away)
  | some t =>
    unfold Physical.Verdict.Result at result
    obtain ⟨last,exit,_,_,_,safe⟩ := result
    refine ⟨_,exit,?_,⟨rfl,rfl,rfl⟩⟩
    intro q out away
    obtain ⟨left,right⟩ := locations space out x (slide+Code.linked.resume)
    simp only [finalMemory, returned]
    rw [safe q left right]
    exact same q out away

theorem confined (l : Layout s b) (src : Source m p rs) (size : rs.length = 1000000)
    (x : Regs) (slide : Word) (noise : Physical.Send.Noise) :
    ∃ e, run m p s b x slide noise = some e ∧ Stable m (finalMemory e) s b ∧
      restores s (slide + Code.linked.resume) e := by
  obtain ⟨post,_,ready,same,eq⟩ := launch l src size x slide noise
  rw [eq]
  exact resultSafe x l.toSpace same (Physical.Image.outcome ready slide noise)

def receipts (p : Word) : Region := ⟨p,160000000⟩

/-- A separate 160 MB source allocation survives the entire modeled
execution. The equality includes padding and unused option payloads. -/
theorem intact (l : Layout s b) (src : Source m p rs) (size : rs.length = 1000000)
    (frame : (receipts p).separate (arena s))
    (apart : ∀ c, c < 8 → (receipts p).separate (extent b c))
    (x : Regs) (slide : Word) (noise : Physical.Send.Noise) :
    ∃ e, run m p s b x slide noise = some e ∧
      ∀ q, (receipts p).contains q → finalMemory e q = m q := by
  obtain ⟨e,exit,safe,_⟩ := confined l src size x slide noise
  exact ⟨e,exit,fun q hit => safe q (away frame hit) (fun c hc => away (apart c hc) hit)⟩

#print axioms confined
#print axioms intact
end NiuePay.A64.Deferred.Capture
