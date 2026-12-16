import ClosureMemory
import DeferredPlan

/-!
Register setup, branch targets and the Rust comparison at each actual
call site. The two observed fields are the entire count and only the
low eight bits of the status. Both mismatch edges lead to the shared
assertion. A test never relies on the proposed ending accumulator.
-/
namespace NiuePay.A64.Deferred.Path
open NiuePay.Batch ColumnMemory ClosureFrame
open ClosureCalls (Call ResultPair)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

def lengths := sliceLengths 1000000

def live (s : Setup) : Regs := fun i =>
  match i with
  | 19 => s.x19
  | 20 => s.x20
  | 29 => s.fp
  | 31 => s.sp
  | _ => 0

def args (s : Setup) (c : Call) (link : Word) : Regs := fun r =>
  match r with
  | 0 => c.setup (live s) 0
  | 1 => c.setup (live s) 1
  | 2 => c.setup (live s) 2
  | 3 => c.setup (live s) 3
  | 21 => if c.site ≤ 33 then c.expected else 0
  | 30 => link
  | _ => live s r

def link (first slide : Word) (c : Call) : Word :=
  slide + ClosureCalls.address first (c.site+1)

structure Bound (image : List Nat) (first slide : Word) (s : Setup) (c : Call) : Prop where
  jump : ClosureCalls.jump image first slide c.site =
    some (slide + AdapterCall.start, link first slide c)
  record : c.setup (live s) 0 = s.sp
  ref : c.setup (live s) 1 = s.x20
  valid : validRange lengths c.lo c.hi
  count : c.expected = c.hi - c.lo
  badCount : c.countFail = 278
  badCode : c.statusFail = 278

def chunks (rows : List Row) (cs : List Call) :=
  cs.map (fun c => selection rows c.lo c.hi)

theorem schedule :
    (∀ pair ∈ measuredRanges, validRange lengths pair.1 pair.2) ∧
    measuredRanges.map (fun pair => (pair.1.toNat, pair.2.toNat)) = Plan.ranges := by
  have all : measuredRanges.all (fun p => decide (validRange lengths p.1 p.2)) = true := by rfl
  exact ⟨fun pair h => of_decide_eq_true (List.all_eq_true.mp all pair h), rfl⟩

variable {image : List Nat} {first slide panic : Word} {s : Setup} {c : Call}
  {cs : List Call} {m : Memory} {b : Bases} {rows : List Row}

theorem bindings (ok : ClosureCalls.agrees image first panic = true) (s : Setup) (slide : Word) :
    ∃ cs, ClosureCalls.decode image first panic = some cs ∧ cs.length = 16 ∧
      cs.map Call.range = measuredRanges ∧ ∀ c ∈ cs, Bound image first slide s c := by
  obtain ⟨_, calls, dec, size, jumps⟩ := ClosureCalls.linked ok slide
  have plan := ClosureCalls.ranges ok
  rw [dec, Option.map_some, Option.some.injEq] at plan
  refine ⟨calls, dec, size, plan, ?_⟩
  intro c h
  obtain ⟨count, code, dest⟩ := jumps c h
  obtain ⟨r, v, _, _, _, eq, _⟩ := ClosureCalls.arguments ok dec (live s) c h
  have mem : c.range ∈ measuredRanges := plan ▸ List.mem_map_of_mem h
  exact ⟨dest, r, v, schedule.1 c.range mem, eq, count, code⟩

theorem chunksEq (same : cs.map Call.range = measuredRanges) (rows : List Row) :
    chunks rows cs = Plan.slices rows Plan.ranges := by
  rw [chunks, Plan.slices, ← schedule.2, ← same, List.map_map, List.map_map]
  rfl

/-- The first two blocks put the literal in x21 before the BL. Later
blocks rematerialize it in x8 after the call. The cut is checked against
the decoded site positions in DeferredImage. -/
def counter (c : Call) (z : Regs) : Word :=
  if c.site ≤ 33 then z 21 else c.expected

theorem counterEq {z : Regs} {lr : Word} (saved : z 21 = args s c lr 21) :
    counter c z = c.expected := by
  rw [counter, saved]
  change (if c.site ≤ 33 then (if c.site ≤ 33 then c.expected else 0) else c.expected) = _
  split <;> simp_all

def route (c : Call) (count : Word) (pair : ResultPair) : Option Nat :=
  if pair.1 = count then
    if pair.2 = 0 then none else some c.statusFail
  else some c.countFail

theorem tested (site : Bound image first slide s c) (source : Backing m b lengths rows)
    (out : Outcome Totals) (small : out.code < 256) :
    let xs := selection rows c.lo c.hi
    route c c.expected (ClosureCalls.observe out.accepted (BitVec.ofNat 64 out.code)) =
      if out.accepted.toNat = xs.length ∧ out.code % 256 = 0 then none else some 278 := by
  have size : (selection rows c.lo c.hi).length = (c.hi - c.lo).toNat := sliceSize source site.valid
  have status : (BitVec.ofNat 64 out.code).setWidth 8 = 0 ↔ out.code % 256 = 0 := by
    rw [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : out.code < 2^64)]
    rfl
  dsimp only [route, ClosureCalls.observe]
  rw [site.count, site.badCount, site.badCode, size]
  have count : out.accepted = c.hi - c.lo ↔ out.accepted.toNat = (c.hi - c.lo).toNat :=
    BitVec.toNat_eq
  simp only [status, count]
  split <;> rename_i h <;> simp only [h, true_and, false_and, if_false]

#print axioms schedule
#print axioms bindings
#print axioms chunksEq
#print axioms counterEq
#print axioms tested
end NiuePay.A64.Deferred.Path
