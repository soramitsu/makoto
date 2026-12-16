import BridgeLoop
import PushResult

/-!
Start on reservation success. Model the copy even on the empty path.
On return from the last batch both its ledger and the vector storage
remain available to the caller, up to the later destruction of Columns.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Bridge
open NiuePay.Batch ColumnMemory
open DeltaStream (Report)
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000
set_option format.width 200
attribute [local irreducible] drive Refill.begin Retail.generate Boundary.evaluate
  Projection.record Generator.totals

structure Reserved (sp : Word) (v : Vectors) (b : Bases) (m : Memory) : Prop where
  layout : Layout sp v b
  space : Allocated v b
  src : Pusher.LiveHeaders m (receipt sp) v b
  data : Pusher.Mirrors m v b

def restart (sp : Word) (e : Environment) (g : Generator.State) (slot : Refill.Slot)
    (seed : Word) (n : Nat) (m : Memory) :=
  drive sp e (passes 65535 n) n 0 ⟨Refill.begin g seed,slot,m⟩

def execute (sp : Word) (e : Environment) (g : Generator.State) (slot : Refill.Slot)
    (seed : Word) (n : Nat) (m : Memory) :=
  restart sp e g slot seed n (Pusher.Copy.run m sp)

variable {sp : Word} {v : Vectors} {b : Bases} {m : Memory} {s : Totals} {o : Report}

theorem lift (h : State sp v b m s) (e : Environment) (g : Generator.State)
    (slot : Refill.Slot) (seed : Word) (n : Nat)
    (fits : ∀ c, c < 8 → min 65535 n ≤ (v c).cap)
    (ok : stream 65535 s ((Retail.generate n seed).map project) = some o) :
    ∃ post w, restart sp e g slot seed n m = some (o,post) ∧ State sp w b post o.totals ∧ Keep sp m post ∧
      ∀ c, c < 8 → (w c).cap = (v c).cap := by
  rw [stream,if_pos (by decide),List.length_map,Retail.count] at ok
  obtain ⟨inv,key⟩ := Refill.prepared g seed
  apply follows (u := ⟨Refill.begin g seed,slot,m⟩) h inv e (passes 65535 n) n 0 fits o
  rw [key]
  exact ok

theorem replay (h : Reserved sp v b m) (ledger : RecordMemory.Represents m (record sp) s)
    (e : Environment) (g : Generator.State) (slot : Refill.Slot) (seed : Word) (n : Nat)
    (fits : ∀ c, c < 8 → min 65535 n ≤ (v c).cap)
    (ok : Projection.record 65535 b s (Retail.generate n seed) v m = some o) :
    ∃ post w, execute sp e g slot seed n m = some (o,post) ∧ State sp w b post o.totals ∧ Keep sp m post ∧
      ∀ c, c < 8 → (w c).cap = (v c).cap := by
  have room : roomFor 65535 (Retail.generate n seed) v := by
    unfold roomFor
    rw [Retail.count]
    exact fits
  rw [implemented (by decide) (by decide) h.space room] at ok
  obtain ⟨z,w,done,state,held,cap⟩ :=
    lift (copied h.layout h.space h.src h.data ledger) e g slot seed n fits ok
  exact ⟨z,w,done,state,(copyFrame h.layout m).trans held,cap⟩

theorem joined (h : Reserved sp v b m) (ledger : RecordMemory.Represents m (record sp) s)
    (e : Environment) (noise : Boundary.Noise) (g : Generator.State) (slot : Refill.Slot)
    (seed : Word) (n : Nat) (size : n < 2^64)
    (fits : ∀ c, c < 8 → min 65535 n ≤ (v c).cap) :
    let rows := (Retail.generate n seed).map project
    ∃ o post w, execute sp e g slot seed n m = some (o,post) ∧
      State sp w b post o.totals ∧ Keep sp m post ∧ (∀ c, c < 8 → (w c).cap = (v c).cap) ∧
      stream 65535 s rows = some o ∧ Summary s rows o ∧
      Boundary.evaluate Boundary.Image.caller noise s rows =
        some (o,List.range (readEnd 65535 n o)) ∧
      (Boundary.timed n o = some o.totals ↔ o.code = 0) ∧
      (o.code ≠ 0 → Boundary.timed n o = none) := by
  have room : roomFor 65535 (Retail.generate n seed) v := by
    unfold roomFor
    rw [Retail.count]
    exact fits
  have len : (Retail.generate n seed).length < 2^64 := by rw [Retail.count]; exact size
  obtain ⟨r,path,ok,spec,timed,bad⟩ := Boundary.joined noise len h.space room s m
  obtain ⟨z,w,done,state,held,cap⟩ := replay h ledger e g slot seed n fits ok
  rw [implemented (by decide) (by decide) h.space room] at ok
  rw [Retail.count] at path timed bad
  exact ⟨r,z,w,done,state,held,cap,ok,spec,path,timed,fun no => (bad no).1⟩

theorem retail (h : Reserved sp v b m)
    (ledger : RecordMemory.Represents m (record sp) Plan.blank)
    (e : Environment) (g : Generator.State) (slot : Refill.Slot)
    (caps : ∀ c, c < 8 → 65535 ≤ (v c).cap) (i : Generator.Inputs) :
    ∃ t post w, Generator.totals i = some t ∧
      execute sp e g slot Retail.seed 1000000 m = some (⟨t,1000000,0⟩,post) ∧
      State sp w b post t ∧ Keep sp m post ∧ (∀ c, c < 8 → (w c).cap = (v c).cap) := by
  obtain ⟨t,totals,ok⟩ := Projection.linked i h.space caps m
  obtain ⟨z,w,ran,state,held,cap⟩ :=
    replay h ledger e g slot Retail.seed 1000000
      (fun c hc => Nat.le_trans (Nat.min_le_left _ _) (caps c hc)) ok
  exact ⟨t,z,w,totals,ran,state,held,cap⟩

#print axioms lift
#print axioms replay
#print axioms joined
#print axioms retail
end NiuePay.A64.Deferred.Capture.Projection.Bridge
