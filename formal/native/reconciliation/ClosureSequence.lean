import ClosureMemory
import ClosureBridge

/-!
Schedule the actual decoded Rust calls. The working memory between
calls retains the public bytes and projects out the adapter's private
stack and temporary assertion slots. The result list is built from
the same returns as those writes.
-/
namespace NiuePay.A64.ClosureSequence
open NiuePay.Batch ColumnMemory RecordMemory ClosureFrame ClosureMemory
open ClosureCalls (Call ResultPair)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

/-- Live registers after the prologue. Only SP, FP, the captured vector
reference and the result pointer are carried across the call blocks. -/
def live (x : Regs) (cols : Word) : Regs := fun i =>
  match i with
  | 19 => x 8
  | 20 => cols
  | 29 => offset (sp x) 160
  | 31 => sp x
  | _ => 0

def args (x : Regs) (cols first slide : Word) (c : Call) : Regs := fun r =>
  let prior := live x cols
  match r with
  | 0 => c.setup prior 0
  | 1 => c.setup prior 1
  | 2 => c.setup prior 2
  | 3 => c.setup prior 3
  | 30 => slide + ClosureCalls.address first (c.site+1)
  | _ => prior r

def Bound (image : List Nat) (first slide : Word) (x : Regs) (cols : Word) (c : Call) :=
  ClosureCalls.jump image first slide c.site =
    some (slide + AdapterCall.start, args x cols first slide c 30) ∧
  args x cols first slide c 0 = sp x ∧ args x cols first slide c 1 = cols ∧
  c.expected = c.hi - c.lo ∧ c.countFail = 278 ∧ c.statusFail = 278

inductive Trace (image : List Nat) (first slide : Word) (x : Regs) (cols : Word)
    (b : Bases) (n : Lengths) :
    Memory → List Call → List ResultPair → Memory → Prop where
  | nil (m : Memory) : Trace image first slide x cols b n m [] [] m
  | cons {c : Call} {m last : Memory} {t : Totals} {out : Outcome Totals}
      {snap : Word → Totals → Memory} {tail : List Call} {results : List ResultPair} :
      Bound image first slide x cols c →
      validRange n c.lo c.hi →
      Represents m (sp x) t →
      (∀ i : Word, ∀ u, i.toNat < (c.hi - c.lo).toNat →
        LocalWrites m (snap i u) b n .carry (sp x) (batchSP x)) →
      (Count.fromMemory snap b c.lo (c.hi - c.lo) t).returns .entry out →
      ClosureBridge.Linked slide (args x cols first slide c) m t
        (fun i u => fetchRow (snap i u) b c.lo (c.hi - c.lo) i) out →
      Trace image first slide x cols b n
        (writeFields m (sp x) out.totals slots) tail results last →
      Trace image first slide x cols b n m (c :: tail)
        (ClosureCalls.observe out.accepted (BitVec.ofNat 64 out.code) :: results) last

variable {x : Regs} {m last entry : Memory} {cols first panic slide : Word}
  {image : List Nat} {b : Bases} {n : Lengths} {cs : List Call}
  {ranges : List (Word × Word)} {t : Totals}

theorem bindings (ok : ClosureCalls.agrees image first panic = true)
    (x : Regs) (cols slide : Word) :
    ∃ calls, ClosureCalls.decode image first panic = some calls ∧ calls.length = 16 ∧
      calls.map Call.range = measuredRanges ∧
      ∀ c ∈ calls, Bound image first slide x cols c := by
  obtain ⟨_, calls, dec, size, jumps⟩ := ClosureCalls.linked ok slide
  have plan := ClosureCalls.ranges ok
  rw [dec, Option.map_some, Option.some.injEq] at plan
  refine ⟨calls, dec, size, plan, ?_⟩
  intro c member
  obtain ⟨count, code, target⟩ := jumps c member
  obtain ⟨a, b, _, _, _, eq, _⟩ := ClosureCalls.arguments ok dec (live x cols) c member
  exact ⟨target, a, b, eq, count, code⟩

/-- Follow all the committed calls. The fresh descriptors, post-store
CPU and adapter continuation are witnesses for this caller's particular
range, stack and row reader. -/
theorem execute (p : Private x cols b n) (header : Header m cols b n)
    (initial : Represents m (sp x) t) (stable : Stable x entry m)
    (bound : ∀ c ∈ cs, Bound image first slide x cols c)
    (schedule : cs.map Call.range = ranges)
    (calls : Count.Calls b n (sp x) (batchSP x) m ranges last) :
    Trace image first slide x cols b n m cs (ranges.map fun (a,d) => (d-a, 0)) last ∧
    Header last cols b n ∧ Stable x entry last := by
  induction calls generalizing cs t with
  | nil =>
    cases cs with
    | nil => exact ⟨.nil _, header, stable⟩
    | cons => contradiction
  | @cons mem final lo hi caller u tail order snap good read writes run perm _ ih =>
    cases cs with
    | nil => contradiction
    | cons c rest =>
      have eq := Option.some.inj (initial.read.symm.trans read)
      subst caller
      rw [List.map_cons, Call.range, List.cons.injEq, Prod.mk.injEq] at schedule
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := schedule
      have one := bound c (by simp)
      obtain ⟨f, v, sep, apart⟩ := launch (y := args x cols first slide c)
        p header rfl one.2.1 one.2.2.1
      have atRecord := one.2.1
      have rep : Represents mem (args x cols first slide c 0) t := by rw [atRecord]; exact initial
      have edge := ClosureBridge.linked
        (read := fun i v => fetchRow (snap i v) b c.lo (c.hi - c.lo) i)
        (out := ⟨u, c.hi - c.lo, 0⟩) f v good rep sep apart run slide
      have same := orderIndependent p.frame.valid mem u perm (.refl slots)
      rw [same] at ih
      obtain ⟨remaining, head, saved⟩ := ih (header.store p u (.refl slots))
        (orderedWriteback p.frame.valid mem u (.refl slots)).1 (stableStep p.frame stable u)
        (fun d h => bound d (List.mem_cons_of_mem _ h)) rfl
      exact ⟨.cons (out := ⟨u, c.hi - c.lo, 0⟩) one good initial writes run edge remaining,
        head, saved⟩

#print axioms bindings
#print axioms execute
end NiuePay.A64.ClosureSequence
