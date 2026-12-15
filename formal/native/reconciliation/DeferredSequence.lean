import DeferredSend

/-!
A single physical memory crosses every call. Stop at the first failed
comparison, retaining both records that the assertion handler receives.
No earlier or later call supplies an independent accumulator.
-/
namespace NiuePay.A64.Deferred.Sequence
open NiuePay.Batch ColumnMemory ClosureFrame
open ClosureCalls (Call)
open Path (lengths)
open Send (Noise)
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def calls (image : List Nat) (first slide : Word) (x : Regs) (s : Setup) (noise : Noise) :
    Memory → List Call → Option (Memory × Nat)
  | m, [] => some (m, 261)
  | m, c :: cs => do
    let (next, dest) ← Send.send image first slide x s c m noise
    match dest with
    | none => calls image first slide x s noise next cs
    | some pc => some (next, pc)

def Failed (x : Regs) (m : Memory) : Prop :=
  ∃ got expected, Slots.readPair x m 96 = some got ∧ Slots.readPair x m 112 = some expected ∧
    got ≠ expected

def Matches (x : Regs) (m : Memory) (result : Option Totals)
    (actual : Option (Memory × Nat)) : Prop :=
  match result with
  | none => actual = some (m, 278) ∧ Failed x m
  | some t => actual = some (m, 261) ∧ RecordMemory.Represents m (sp x) t

variable {x : Regs} {cols : Word} {b : Bases} {rows : List Row}
  {m entry : Memory} {t : Totals} {image : List Nat} {first slide panic : Word}
  {s : Setup} {cs : List Call}

private theorem mismatch {c : Call} (r : ClosureCalls.ResultPair)
    (failed : Path.route c c.expected r = some 278) : r ≠ (c.expected, 0) := by
  rintro rfl
  simp [Path.route] at failed

theorem iterate (p : View480.Private x cols b lengths)
    (st : Send.State x cols b rows entry m t) (stack : s.sp = sp x) (ref : s.x20 = cols)
    (bound : ∀ c ∈ cs, Path.Bound image first slide s c) (noise : Noise) :
    ∃ last, Stable x entry last ∧
      (∀ q, ¬(View480.space x).contains q → last q = entry q) ∧
      Matches x last (Plan.invoke t (Path.chunks rows cs))
        (calls image first slide x s noise m cs) := by
  induction cs generalizing m t with
  | nil => exact ⟨m, st.saves, st.other, rfl, st.record⟩
  | cons c cs ih =>
    have site := bound c List.mem_cons_self
    obtain ⟨out, next, run, send, after, small, seen, needed⟩ :=
      Send.transfer p st stack ref site noise
    have tail : ∀ k ∈ cs, Path.Bound image first slide s k :=
      fun k h => bound k (List.mem_cons_of_mem c h)
    change ∃ last, _ ∧ _ ∧ Matches x last
      (Plan.invoke t (selection rows c.lo c.hi :: Path.chunks rows cs)) _
    rw [Plan.invoke, run, calls, send]
    simp only [bind, Option.bind_some]
    by_cases ok : out.accepted.toNat = (selection rows c.lo c.hi).length ∧ out.code % 256 = 0
    · rw [if_pos ok, if_pos ok]
      exact ih after tail
    · rw [if_neg ok, if_neg ok]
      refine ⟨next, after.saves, after.other, rfl, _, _, seen, needed, mismatch _ ?_⟩
      exact (Path.tested site st.source out small).trans (if_neg ok)

theorem start (p : View480.Private x cols b lengths)
    (capture : read64 m (x 0) = some cols)
    (header : ClosureMemory.Header m cols b lengths)
    (source : Backing m b lengths rows) :
    ClosureFrame.start prefixWords x m = some (prepared x m cols) ∧
    Send.State x cols b rows (startMem x m cols) (startMem x m cols) Plan.blank := by
  obtain ⟨setup, empty⟩ := initial p.frame capture
  exact ⟨setup, header.keep p.prior (outsideFrame p.frame),
    ClosureMemory.backing p.prior source, empty, fun _ _ => rfl, fun _ _ => rfl⟩

#print axioms iterate
#print axioms start
end NiuePay.A64.Deferred.Sequence
