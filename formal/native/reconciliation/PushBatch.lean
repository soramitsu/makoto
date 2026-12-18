import PushSteps
import PushFrame
import PushFields

/-!
Alternate the generator with the guarded column stores. The scratch
slot produced by one iteration is the initial slot for the next.
Only a return through all eight fast paths continues the countdown.
The scalar representation splits the private frame into disjoint
cache, header and receipt memories and assumes stable heap ownership.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option format.width 200
attribute [local irreducible] Refill.step resume walk fields Retail.receipt Retail.generate
  Refill.endSeed clear

structure Stage where
  regs : Generator.State
  slot : Refill.Slot
  mem : Buffers

def pump (p q : Word) (noise : Nat → Clobber) : Nat → Stage → Option Stage
  | 0, s => some s
  | n+1, s => do
    let (t,slot) ← Refill.step s.regs s.slot
    let r ← fields (Refill.view slot q) q
    let .done out ← walk p r 8 0 s.mem | none
    pump p q noise n ⟨resume t (noise n),slot,out⟩

def reset (p : Word) (s : Stage) : Stage :=
  {s with mem := ⟨writeLengths s.mem.head p (fun _ => 0),s.mem.data⟩}

variable {s : Stage} {p q : Word} {v : Vectors} {b : Bases}

theorem cleared (h : Ready s.mem p v b) : Ready (reset p s).mem p (clear v) b := by
  refine ⟨resets h.1,?_,?_⟩
  · unfold clear
    exact h.2.1
  · unfold clear
    exact ⟨h.2.2.fits,h.2.2.aligned,h.2.2.apart⟩

theorem filled (h : Ready s.mem p v b) (inv : Refill.Live s.regs)
    (fit : q.toNat + 160 < 2^64) (noise : Nat → Clobber) (n : Nat)
    (fits : ∀ c, c < 8 → (v c).len + n ≤ (v c).cap) :
    ∃ t out, pump p q noise n s = some t ∧
      attempt v (Retail.generate n (s.regs.x 21)) = some out ∧
      Ready t.mem p out b ∧ Refill.Live t.regs ∧
      t.regs.x 21 = Refill.endSeed n (s.regs.x 21) := by
  induction n generalizing s v with
  | zero =>
    rw [pump,Retail.generate,Refill.endSeed]
    exact ⟨s,v,rfl,rfl,h,inv,rfl⟩
  | succ n ih =>
    obtain ⟨z,slot,step,lv,seed,bytes,_⟩ := Refill.iteration inv s.slot
    have view := fromSlot bytes q fit
    have spareNow : spare v = true := by
      apply (spareEq _).mpr
      intro c hc
      have := fits c hc
      omega
    let r := project (Retail.receipt (s.regs.x 21)).1
    let after := written s.mem p v b r 8
    let mid : Stage := ⟨resume z (noise n),slot,after⟩
    have room (c : Nat) (hc : c < 8) :
        (append stores v r c).len + n ≤ (append stores v r c).cap := by
      have here := safe h.2.2 spareNow r c hc
      rw [here.size,here.stable]
      have := fits c hc
      omega
    have ran := complete h.1 h.2.2 spareNow r
    obtain ⟨kept,same,_⟩ := survives lv (noise n)
    have state : mid.regs.x 21 = (Retail.receipt (s.regs.x 21)).2 := same.trans seed
    obtain ⟨t,out,done,attempted,ready,last,final⟩ :=
      ih (s := mid) (live h spareNow r) kept room
    rw [state] at attempted final
    -- Identify the single-step seed through the earlier producer trace.
    -- This uses the same iteration, including the optional fourth draw.
    have trace : Refill.drive Refill.quiet q 1 0 s.regs s.slot =
        some ⟨z,slot,[r]⟩ := by
      have projected := Refill.projected bytes q fit
      rw [Refill.drive]
      simp only [step,Option.bind_eq_bind,Option.bind_some,projected]
      rfl
    obtain ⟨tr,observed,_,lastSeed,_⟩ := Refill.sequence fit Refill.quiet 1 0 inv s.slot
    have one : Refill.endSeed 1 (s.regs.x 21) = (Retail.receipt (s.regs.x 21)).2 := by
      rw [Option.some.inj (observed.symm.trans trace)] at lastSeed
      exact lastSeed.symm.trans seed
    have next : Refill.endSeed (n+1) (s.regs.x 21) =
        Refill.endSeed n (Retail.receipt (s.regs.x 21)).2 := by
      rw [Nat.add_comm n 1,(Refill.splitAt 1 n _).2,one]
    rw [pump,Retail.generate,attempt,if_pos spareNow,next]
    refine ⟨t,out,?_,attempted,ready,last,final⟩
    simp only [step,Option.bind_eq_bind,Option.bind_some,view]
    change (walk p r 8 0 s.mem).bind _ = _
    rw [ran]
    exact done

theorem block (h : Ready s.mem p v b) (inv : Refill.Live s.regs)
    (fit : q.toNat + 160 < 2^64) (noise : Nat → Clobber) (n : Nat)
    (fits : ∀ c, c < 8 → n ≤ (v c).cap) :
    ∃ t out, pump p q noise n (reset p s) = some t ∧
      Reused v out (Retail.generate n (s.regs.x 21)) ∧
      Ready t.mem p out b ∧ Refill.Live t.regs ∧
      t.regs.x 21 = Refill.endSeed n (s.regs.x 21) := by
  have room (c : Nat) (hc : c < 8) : (clear v c).len + n ≤ (clear v c).cap := by
    simpa only [clear,Nat.zero_add] using fits c hc
  obtain ⟨t,out,done,active,ready,last,final⟩ :=
    filled (s := reset p s) (cleared h) inv fit noise n room
  obtain ⟨_,built,reuse⟩ := refilled v (Retail.generate n (s.regs.x 21))
    (by rw [Retail.count]; exact fits)
  have eq := Option.some.inj (built.symm.trans active)
  subst out
  exact ⟨t,_,done,reuse,ready,last,final⟩

#print axioms cleared
#print axioms filled
#print axioms block
end NiuePay.A64.Deferred.Capture.Projection.Pusher
