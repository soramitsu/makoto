import PushCopy
import PushImage
import PushLoop

/-!
After successful reservation the caller copies the vector headers
and reuses their old location as a receipt slot. The logical slot can
start with any contents. No old byte is trusted as an active field.
Only the matching helper, generator and constants enter this model.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory
open DeltaStream (Report)
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option format.width 200
attribute [local irreducible] Refill.begin Retail.generate visit record Generator.totals
  Boundary.evaluate

structure Start where
  sp : Word
  stack : Memory
  data : Memory
  regs : Generator.State
  slot : Refill.Slot

structure Reserved (x : Start) (v : Vectors) (b : Bases) : Prop where
  fit : x.sp.toNat + 608 ≤ 2^64
  aligned : x.sp.toNat % 8 = 0
  source : LiveHeaders x.stack (offset x.sp 416) v b
  payload : Mirrors x.data v b
  space : Allocated v b

def launch (x : Start) (seed : Word) : Stage :=
  ⟨Refill.begin x.regs seed,x.slot,⟨Copy.run x.stack x.sp,x.data⟩⟩

def execute (words init body table : List Nat) (x : Start) (b : Bases)
    (noise : Nat → Clobber) (seed : Word) (n : Nat) (s : Totals) : Option Report :=
  if Code.accepts words && Refill.Code.accepts init body table then
    if n = 0 then some ⟨s,0,0⟩
    else visit (offset x.sp 224) (offset x.sp 416) b noise (passes 65535 n)
      n s 0 (launch x seed)
  else none

def run := execute Code.words Refill.Code.initWords Refill.Code.bodyWords Refill.Code.constants

variable {x : Start} {v : Vectors} {b : Bases}

theorem recorded (h : Reserved x v b) (noise : Nat → Clobber) (seed : Word)
    (n : Nat) (fits : ∀ c, c < 8 → min 65535 n ≤ (v c).cap) (s : Totals) :
    run x b noise seed n s =
      record 65535 b s (Retail.generate n seed) v x.data := by
  have room : roomFor 65535 (Retail.generate n seed) v := by
    unfold roomFor
    rw [Retail.count]
    exact fits
  rw [implemented (by decide) (by decide) h.space room,stream,if_pos (by decide),
    List.length_map,Retail.count]
  simp only [run,execute,Code.matched.2,Refill.Code.accepted,Bool.true_and,if_true]
  by_cases zero : n = 0
  · subst n
    rw [if_pos rfl,Retail.generate]
    rfl
  have fit : (offset x.sp 416).toNat + 160 < 2^64 := by
    have := h.fit
    rw [position (by omega)]
    omega
  have heads := Copy.ready h.fit h.aligned h.source
  have ready : Ready (launch x seed).mem (offset x.sp 224) v b := ⟨heads,h.payload,h.space⟩
  have init : Refill.Live (launch x seed).regs ∧ (launch x seed).regs.x 21 = seed :=
    Refill.prepared x.regs seed
  rw [if_neg zero,agrees ready init.1 fit noise _ n fits,init.2]

/-- The index trace and committed prefix are those of the checked
caller. On refusal the returned ledger excludes the uncommitted
suffix, even though its batch was fully generated and stored. -/
theorem joined (h : Reserved x v b) (noise : Nat → Clobber) (upper : Boundary.Noise)
    (seed : Word) (n : Nat) (size : n < 2^64)
    (fits : ∀ c, c < 8 → min 65535 n ≤ (v c).cap) (s : Totals) :
    let rows := (Retail.generate n seed).map project
    ∃ o, run x b noise seed n s = some o ∧
      Boundary.evaluate Boundary.Image.caller upper s rows =
        some (o,List.range (readEnd 65535 n o)) ∧
      Summary s rows o ∧ (Boundary.timed n o = some o.totals ↔ o.code = 0) ∧
      (o.code ≠ 0 → Boundary.timed n o = none) := by
  have length : (Retail.generate n seed).length < 2^64 := by rw [Retail.count]; exact size
  have room : roomFor 65535 (Retail.generate n seed) v := by
    unfold roomFor
    rw [Retail.count]
    exact fits
  obtain ⟨o,path,actual,post,timed,bad⟩ := Boundary.joined upper length h.space room s x.data
  rw [Retail.count] at path timed bad
  exact ⟨o,(recorded h noise seed n fits s).trans actual,path,post,timed,fun e => (bad e).1⟩

theorem retail (h : Reserved x v b) (caps : ∀ c, c < 8 → 65535 ≤ (v c).cap)
    (noise : Nat → Clobber) (i : Generator.Inputs) :
    ∃ t, Generator.totals i = some t ∧
      run x b noise Retail.seed 1000000 Plan.blank = some ⟨t,1000000,0⟩ ∧
      Boundary.timed 1000000 ⟨t,1000000,0⟩ = some t := by
  obtain ⟨t,totals,eq⟩ := Projection.linked i h.space caps x.data
  have fits : ∀ c, c < 8 → min 65535 1000000 ≤ (v c).cap :=
    fun c hc => Nat.le_trans (Nat.min_le_left _ _) (caps c hc)
  exact ⟨t,totals,(recorded h noise Retail.seed 1000000 fits Plan.blank).trans eq,rfl⟩

#print axioms recorded
#print axioms joined
#print axioms retail
end NiuePay.A64.Deferred.Capture.Projection.Pusher
