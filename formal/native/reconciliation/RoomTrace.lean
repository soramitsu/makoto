import RoomIteration
import RoomWriteback

/-!
Track the first caller write or a direct exit in the linked ARM64 batch.
Before either cut, only SP-relative stores are allowed. The expression
tree retains the actual register bank and private stack at the cut. Its
ordinary observation must reduce to the released entry or row interpreter.
An arbitrary replacement continuation distinguishes reaching that state
from merely reconstructing a compatible record from the return value.
-/
namespace NiuePay.A64.Room.Trace
open NiuePay.Batch ColumnMemory RecordMemory Writeback
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Handler (α : Type) := Bool → CPU → Option α

structure Committed {α : Type} (path : Handler α → Option α)
    (c : Context) (m : Memory) (p : Word) (out : Outcome Totals) : Prop where
  reached : ∃ s, (∀ k, path k = k true s) ∧ Snapshot c s m p ∧
    throughReturn image c s p m = some (.ret out, writeFields m p out.totals slots)
  record : Represents (writeFields m p out.totals slots) p out.totals
  read : readTotals (writeFields m p out.totals slots) p = some out.totals
  outside : Outside p m (writeFields m p out.totals slots)

-- The symbolic tests have the same order and polarity as the interpreter.
-- A caller can observe the cut itself instead of executing the suffix.
private inductive Route where
  | fault
  | more (fast : Bool) (i : Word) (t : Totals)
  | stop (write : Bool) (s : CPU)
  | select (p : Prop) (d : Decidable p) (yes no : Route)

private def Route.test (cond : Prop) [d : Decidable cond] (yes no : Route) : Route :=
  .select cond d yes no

private def pristine (s : CPU) : Bool :=
  !s.stored && slots.all fun i => match s.stores i with | .unknown => true | _ => false

private def observe {α : Type} (more : Bool → Word → Totals → α) (k : Handler α) :
    Route → Option α
  | .fault => none
  | .more f i t => some (more f i t)
  | .stop write s => if pristine s then k write s else none
  | .select cond d yes no => @ite _ cond d (observe more k yes) (observe more k no)

private theorem reached {α : Type} {more : Bool → Word → Totals → α} {out : α}
    {k : Handler α} (route : Route) (stop : ∀ f i t, more f i t ≠ out)
    (ok : observe more k route = some out) :
    ∃ w s, pristine s = true ∧ k w s = some out ∧
      ∀ h, observe more h route = h w s := by
  induction route with
  | fault => cases ok
  | more f i t => exact False.elim (stop f i t (Option.some.inj ok))
  | stop w s =>
    rw [observe] at ok
    split at ok
    · rename_i clear
      exact ⟨w, s, clear, ok, fun h => by rw [observe, if_pos clear]⟩
    · cases ok
  | select cond d yes no left right =>
    letI := d
    by_cases h : cond
    · simp only [observe, if_pos h] at ok ⊢
      exact left ok
    · simp only [observe, if_neg h] at ok ⊢
      exact right ok

private def revisit (c : Context) (s : CPU) (fast : Bool) : Route :=
  match head c s fast with
  | some (.loop f i t) => if f == fast then .more f i t else .fault
  | _ => .fault

private def testFlags (flags : Flags) (cond : Cond) (taken fall : Route) : Route :=
  match flags, cond with
  | .add x y, .hs => .test (y.toNat + x.toNat < 2^64) fall taken
  | f, .eq | f, .ne =>
    let yes := match cond with | .eq => taken | _ => fall
    let no := match cond with | .eq => fall | _ => taken
    match f with
    | .compare x y => .test (x = y) yes no
    | .compareByte x y => .test (x = y) yes no
    | .add x y => .test (x + y = 0) yes no
    | .checkedByte x y z w => .test (x = y ∧ z = w) yes no
    | _ => .fault
  | _, _ => .fault

private def localOnly : Instr → Bool
  | .memory false _ reg _ | .pair false _ _ reg _ => reg == 31
  | _ => true

-- The entry stops at the first indexed read. A row executes that read
-- and stops only upon returning or reaching the same loop again.
private def follow (mode : Option Bool) (c : Context) : Nat → Nat → CPU → Route
  | 0, _, _ => .fault
  | fuel+1, pc, s =>
    let go := fun dest u =>
      match mode with
      | none => follow mode c fuel dest u
      | some fast =>
        if dest == loopPC fast then revisit c u fast
        else if dest == loopPC (!fast) then .fault else follow mode c fuel dest u
    let next := fun op =>
      if localOnly op then
        match transfer c s op with | some u => go (pc+1) u | none => Route.fault
      else Route.fault
    if pc == 272 then .stop true s
    else if pc == 279 then .stop false s
    else match image[pc]?.bind (decodeRoom pc) with
    | some (.base (.indexed true 30 20 8)) =>
      if mode.isSome then next (.indexed true 30 20 8)
      else if pc == 68 then revisit c s true
      else if pc == 130 then revisit c s false else .fault
    | some (.base (.jump dest)) => go dest s
    | some (.base (.bCond cond dest)) => testFlags s.flags cond (go dest s) (go (pc+1) s)
    | some (.higher dest) =>
      match s.flags with
      | .compare x y => .test (x ≤ y) (go (pc+1) s) (go dest s)
      | _ => .fault
    | some (.base (.cbz narrow nonzero a dest)) =>
      let yes := if nonzero then pc+1 else dest
      let no := if nonzero then dest else pc+1
      if narrow then
        match s.x a with
        | .byte x => .test (x = 0) (go yes s) (go no s)
        | _ => .fault
      else
        match scalar c (s.x a) with
        | some x => .test (x = 0) (go yes s) (go no s)
        | none => .fault
    | some (.base (.tbnz a 0 dest)) =>
      match s.x a with
      | .carryBit sum => .test (sum < 2^64) (go (pc+1) s) (go dest s)
      | _ => .fault
    | some (.incHs d a) =>
      match incHs c s d a with | some u => go (pc+1) u | none => .fault
    | some (.base op) => next op
    | _ => .fault

def rowPath (fast : Bool) (n : Lengths) (i : Word) (t : Totals) (r : Row)
    (k : Handler (Exit Totals)) : Result :=
  observe (fun _ => Exit.more) k
    (follow (some fast) ⟨n, t, some (i,r)⟩ 64 (loopPC fast) (atHead fast t))

def entryPath (n : Lengths) (t : Totals) (k : Handler Cut) : Option Cut :=
  observe Cut.loop k (follow none ⟨n,t,none⟩ 100 0 abi)

private def rowHandler (c : Context) (m : Memory) (p : Word) : Handler (Exit Totals)
  | true, s => (throughReturn image c s p m).map Prod.fst
  | false, _ => none

private def entryHandler (c : Context) (m : Memory) (p : Word) : Handler Cut
  | true, s => do
    let (.ret out, _) ← throughReturn image c s p m | none
    guard (out.code == 0)
    return .done out
  | false, s => do
    let .ret out ← run (fetch image) c 9 279 s | none
    guard (out.code == 7)
    return .done out

theorem entryProjection (n : Lengths) (t : Totals) (m : Memory) (p : Word) :
    entryPath n t (entryHandler ⟨n,t,none⟩ m p) = entry n t := by
  unfold entry
  rw [endian]
  rfl

theorem rowProjection (fast : Bool) (n : Lengths) (i : Word) (t : Totals)
    (r : Row) (m : Memory) (p : Word) :
    rowPath fast n i t r (rowHandler ⟨n,t,some (i,r)⟩ m p) = iteration fast n i t r := by
  unfold iteration
  rw [endian]
  cases fast <;> rfl

variable {m : Memory} {p : Word} {n : Lengths} {i : Word} {t : Totals}
  {r : Row} {fast : Bool} {out : Outcome Totals} {c : Context} {s : CPU}

private theorem initial (valid : Valid p) (clear : pristine s = true)
    (before : c.row = none → Represents m p c.initial) : Snapshot c s m p := by
  refine ⟨valid, fun _ => before, ?_⟩
  intro j bound x read
  have slot : wordOffset j ∈ slots := by rw [slot_iff, wordOffset]; omega
  simp only [pristine, Bool.and_eq_true, List.all_eq_true] at clear
  have free := clear.2 _ slot
  cases eq : s.stores (wordOffset j) <;> simp [eq, scalar] at read free

private theorem committed {α : Type} {path : Handler α → Option α} {after : Memory}
    (visit : ∀ k, path k = k true s) (snap : Snapshot c s m p)
    (returned : throughReturn image c s p m = some (.ret out, after)) :
    Committed path c m p out := by
  obtain ⟨eq, record, read, outside⟩ := returnedBytes snap returned
  subst after
  exact ⟨⟨s, visit, snap, returned⟩, record, read, outside⟩

/-- A returning row always executes all twelve word stores. In particular
a refusal after earlier rows returns their accumulated totals. -/
theorem rowTrace (valid : Valid p) (ok : iteration fast n i t r = some (.ret out)) :
    Committed (rowPath fast n i t r) ⟨n,t,some (i,r)⟩ m p out := by
  rw [← rowProjection fast n i t r m p] at ok
  unfold rowPath at ok
  obtain ⟨w, cpu, clear, result, visit⟩ :=
    reached (more := fun _ => Exit.more) (out := .ret out) _ (fun _ _ _ e => nomatch e) ok
  cases w with
  | false => cases result
  | true =>
    rw [rowHandler, Option.map_eq_some_iff] at result
    obtain ⟨⟨exit, after⟩, returned, eq⟩ := result
    cases eq
    exact committed visit (initial valid clear (fun e => nomatch e)) returned

/-- Malformed lengths reach the restore sequence at PC 279 without
executing the caller stores. Its accepted count and error code come from RET. -/
structure Bypassed (n : Lengths) (t : Totals) (m : Memory) (p : Word)
    (out : Outcome Totals) : Prop where
  reached : ∃ s, (∀ k, entryPath n t k = k false s) ∧ Snapshot ⟨n,t,none⟩ s m p ∧
    run (fetch image) ⟨n,t,none⟩ 9 279 s = some (.ret out)
  invalid : ¬n.valid
  status : out = ⟨t, 0, 7⟩
  read : readTotals m p = some out.totals

private theorem entryExit (ok : entry n t = some (.done out)) :
    if n.valid then out = ⟨t, 0, 0⟩ else out = ⟨t, 0, 7⟩ := by
  rw [selector] at ok
  split at ok
  · rename_i h
    rw [if_pos h]
    split at ok
    · cases ok
      rfl
    · split at ok <;> cases ok
  · rename_i h
    rw [if_neg h]
    cases ok
    rfl

/-- Valid empty input uses the ordinary physical writeback. An invalid
shape instead skips directly to register restoration, leaving the input intact. -/
theorem entryTrace (input : Represents m p t) (ok : entry n t = some (.done out)) :
    if n.valid then Committed (entryPath n t) ⟨n,t,none⟩ m p out
    else Bypassed n t m p out := by
  have shape := entryExit ok
  rw [← entryProjection n t m p] at ok
  unfold entryPath at ok
  obtain ⟨w, cpu, clear, result, visit⟩ :=
    reached (more := Cut.loop) (out := .done out) _ (fun _ _ _ e => nomatch e) ok
  have snap : Snapshot ⟨n,t,none⟩ cpu m p := initial input.toValid clear (fun _ => input)
  cases w with
  | false =>
    cases done : run (fetch image) ⟨n,t,none⟩ 9 279 cpu with
    | none => simp [entryHandler, done] at result
    | some exit =>
      cases exit with
      | more => simp [entryHandler, done] at result
      | ret value =>
        by_cases code : value.code = 7
        case neg => simp [entryHandler, done, guard, code, failure] at result
        simp [entryHandler, done, guard, code] at result
        subst value
        split <;> rename_i v
        · rw [if_pos v] at shape
          simp [shape] at code
        · rw [if_neg v] at shape
          exact ⟨⟨cpu, visit, snap, done⟩, v, shape, by rw [shape]; exact input.read⟩
  | true =>
    cases done : throughReturn image ⟨n,t,none⟩ cpu p m with
    | none => simp [entryHandler, done] at result
    | some pair =>
      obtain ⟨exit, after⟩ := pair
      cases exit with
      | more => simp [entryHandler, done] at result
      | ret value =>
        by_cases code : value.code = 0
        case neg => simp [entryHandler, done, guard, code, failure] at result
        simp [entryHandler, done, guard, code] at result
        subst value
        split <;> rename_i v
        · exact committed visit snap done
        · rw [if_neg v] at shape
          simp [shape] at code

#print axioms entryProjection
#print axioms rowProjection
#print axioms entryTrace
#print axioms rowTrace
end NiuePay.A64.Room.Trace
