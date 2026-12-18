import BridgeMemory

/-!
Fill the next batch without reconstructing either the headers or
the payload from a logical row list. Retain the generator's private
scratch slot and relative cache as separate components.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory Pusher
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option format.width 200
attribute [local irreducible] Refill.step Pusher.resume store Pusher.fields Retail.receipt
  Retail.generate clear

structure Machine where
  regs : Generator.State
  slot : Refill.Slot
  mem : Memory

def produce (sp : Word) (noise : Nat → Clobber) : Nat → Machine → Option Machine
  | 0, u => some u
  | n+1, u => do
    let (t,slot) ← Refill.step u.regs u.slot
    let row ← Pusher.fields (Refill.view slot (receipt sp)) (receipt sp)
    let m ← store (columns sp) row 8 0 u.mem
    produce sp noise n ⟨Pusher.resume t (noise n),slot,m⟩

def fill (sp : Word) (noise : Nat → Clobber) (n : Nat) (u : Machine) :=
  produce sp noise n {u with mem := reset sp u.mem}

variable {sp : Word} {b : Bases} {v : Vectors} {u : Machine} {s : Totals}

attribute [local irreducible] Refill.endSeed

theorem stepSeed (inv : Refill.Live u.regs) (fit : (receipt sp).toNat + 160 < 2^64)
    (n : Nat) : Refill.endSeed (n+1) (u.regs.x 21) =
      Refill.endSeed n (Retail.receipt (u.regs.x 21)).2 := by
  obtain ⟨z,slot,step,_,seed,bytes,_⟩ := Refill.iteration inv u.slot
  have trace : Refill.drive Refill.quiet (receipt sp) 1 0 u.regs u.slot =
      some ⟨z,slot,[project (Retail.receipt (u.regs.x 21)).1]⟩ := by
    have projected := Refill.projected bytes (receipt sp) fit
    rw [Refill.drive]
    simp only [step,Option.bind_eq_bind,Option.bind_some,projected]
    rfl
  obtain ⟨tr,observed,_,lastSeed,_⟩ := Refill.sequence fit Refill.quiet 1 0 inv u.slot
  have one : Refill.endSeed 1 (u.regs.x 21) = (Retail.receipt (u.regs.x 21)).2 := by
    rw [Option.some.inj (observed.symm.trans trace)] at lastSeed
    exact lastSeed.symm.trans seed
  rw [Nat.add_comm n 1,(Refill.splitAt 1 n _).2,one]

theorem produced (h : State sp v b u.mem s) (inv : Refill.Live u.regs)
    (noise : Nat → Clobber) (n : Nat)
    (fits : ∀ c, c < 8 → (v c).len + n ≤ (v c).cap) :
    ∃ w out, produce sp noise n u = some w ∧
      attempt v (Retail.generate n (u.regs.x 21)) = some out ∧
      State sp out b w.mem s ∧ Refill.Live w.regs ∧
      w.regs.x 21 = Refill.endSeed n (u.regs.x 21) ∧ Keep sp u.mem w.mem := by
  induction n generalizing u v with
  | zero =>
    rw [produce,Retail.generate]
    exact ⟨u,v,rfl,rfl,h,inv,by unfold Refill.endSeed; rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨z,slot,step,lv,seed,bytes,_⟩ := Refill.iteration inv u.slot
    have bound := h.layout.fit
    have fit : (receipt sp).toNat + 160 < 2^64 := by
      rw [receipt,h.layout.position (by decide)]
      omega
    have data := fromSlot bytes (receipt sp) fit
    have ok : spare v = true := (spareEq v).mpr (by
      intro c hc
      have := fits c hc
      omega)
    let r := project (Retail.receipt (u.regs.x 21)).1
    let mid : Machine :=
      ⟨Pusher.resume z (noise n),slot,combined (columns sp) u.mem v b r 8⟩
    obtain ⟨pushed,ready,stable⟩ := added h ok r
    have room (c : Nat) (hc : c < 8) :
        (append stores v r c).len + n ≤ (append stores v r c).cap := by
      have here := safe h.space ok r c hc
      rw [here.size,here.stable]
      have := fits c hc
      omega
    obtain ⟨keptRegs,same,_⟩ := survives lv (noise n)
    have state : mid.regs.x 21 = (Retail.receipt (u.regs.x 21)).2 := same.trans seed
    obtain ⟨w,out,done,attempted,good,last,final,held⟩ := ih (u := mid) ready keptRegs room
    rw [state] at attempted final
    rw [stepSeed (u := u) (sp := sp) inv fit,Retail.generate,attempt,if_pos ok]
    refine ⟨w,out,?_,attempted,good,last,final,stable.trans held⟩
    rw [produce]
    simp only [step,Option.bind_eq_bind,Option.bind_some,data]
    change (store (columns sp) r 8 0 u.mem).bind _ = _
    rw [pushed]
    exact done

theorem filled (h : State sp v b u.mem s) (inv : Refill.Live u.regs)
    (noise : Nat → Clobber) (n : Nat) (fits : ∀ c, c < 8 → n ≤ (v c).cap) :
    ∃ w out, fill sp noise n u = some w ∧
      Reused v out (Retail.generate n (u.regs.x 21)) ∧
      State sp out b w.mem s ∧ Refill.Live w.regs ∧
      w.regs.x 21 = Refill.endSeed n (u.regs.x 21) ∧ Keep sp u.mem w.mem := by
  have room (c : Nat) (hc : c < 8) : (clear v c).len + n ≤ (clear v c).cap := by
    simpa only [clear,Nat.zero_add] using fits c hc
  obtain ⟨w,out,done,active,good,last,final,held⟩ :=
    produced (u := {u with mem := reset sp u.mem}) (cleared h) inv noise n room
  obtain ⟨_,built,reuse⟩ := refilled v (Retail.generate n (u.regs.x 21))
    (by rw [Retail.count]; exact fits)
  have eq := Option.some.inj (built.symm.trans active)
  subst out
  exact ⟨w,_,done,reuse,good,last,final,(resetFrame h).trans held⟩

#print axioms stepSeed
#print axioms produced
#print axioms filled
end NiuePay.A64.Deferred.Capture.Projection.Bridge
