import Soundness
import Tasks
import Values

/-!
Connect the call under a mutex to the ordinary control-flow proof. Each
acquisition supplies the current content and a fresh allocation stream.
The firing relation includes every completed execution, even hypothetical
faults and missing returns. Correctness rules those cases out.
-/
namespace Makoto.S1

variable {S Q V F : Type}

/-- The closure's other arguments are captured in `enter`. Its first
    mutable formal must actually receive the old content. -/
structure LockCall (S Q V : Type) where
  id : Nat
  enter : V → Tasks.Oracle → S
  content : S → V
  snapshot : ∀ old oracle, content (enter old oracle) = old
  resume : V → Q

namespace LockCall

def outcome (call : LockCall S Q V) (t : S) : Flow V → Except Fault (V × V)
  | .ret v => .ok (call.content t, v)
  | .fault f => .error f
  | _ => .error ⟨call.id, 0, "missing-return", 0⟩

def under (call : LockCall S Q V) (p : Program S V) : Tasks.Lock Q V Fault where
  body old oracle out :=
    ∃ t x g, Run p (p.lookup call.id).body (call.enter old oracle) t x g ∧
      x ≠ .cut ∧ out = call.outcome t x
  requires old := ∀ oracle, (p.lookup call.id).pre (call.enter old oracle)
  ensures old new v :=
    ∃ oracle t, call.content t = new ∧ (p.lookup call.id).post (call.enter old oracle) t v
  resume := call.resume

variable {call : LockCall S Q V} {p : Program S V} {old : V} {oracle : Tasks.Oracle}
  {out : Except Fault (V × V)} {s : Tasks.Spec Q V} {tag cellTag : Tasks.Tag}

theorem execution (ok : Correct p) (pre : (call.under p).requires old)
    (ran : (call.under p).body old oracle out) :
    ∃ t v g, out = .ok (call.content t, v) ∧ g ∧
      Run p (p.lookup call.id).body (call.enter old oracle) t (.ret v) g ∧
      (p.lookup call.id).post (call.enter old oracle) t v := by
  obtain ⟨t, x, g, r, complete, eq⟩ := ran
  obtain ⟨checked, result⟩ := ok.safe call.id _ (pre oracle) _ _ _ r
  obtain ⟨v, ret, post⟩ := result.resolve_left complete
  subst x
  exact ⟨t, v, g, eq, checked, r, post⟩

theorem enabled (ok : Correct p) (total : (p.lookup call.id).total = true)
    (pre : (call.under p).requires old) (choices : Tasks.Oracle) :
    Terminates p (p.lookup call.id).body (call.enter old choices) ∧
      ∃ new v, (call.under p).body old choices (.ok (new, v)) := by
  obtain ⟨tree, t, v, g, run, _, _⟩ := ok.total call.id _ (pre choices) total
  exact ⟨tree, call.content t, v, t, .ret v, g, run, by simp, rfl⟩

/-- Local calls must pass the current refinement to the callee, then
    establish the cell refinement and caller continuation from its declared
    postcondition alone. No execution assumptions occur in these goals. -/
structure Goals (p : Program S V) (s : Tasks.Spec Q V) (tag cellTag : Tasks.Tag)
    (call : LockCall S Q V) : Prop where
  total : (p.lookup call.id).total = true
  pre : ∀ old, s.cell cellTag old → ∀ choices, (p.lookup call.id).pre (call.enter old choices)
  publish : ∀ old, s.cell cellTag old → ∀ choices t v,
    (p.lookup call.id).post (call.enter old choices) t v →
    s.cell cellTag (call.content t) ∧ s.frame tag (call.resume v)

/-- Derive the scheduler's lock obligations from the program VC theorem. -/
theorem sound (all : AllGoals p) (rule : Goals p s tag cellTag call) :
    Tasks.Lock.Goals s tag cellTag (call.under p) := by
  have correct := Makoto.S1.sound all
  refine ⟨rule.pre, ?_, ?_, ?_⟩
  · intro old _ pre choices
    exact (enabled correct rule.total pre choices).2
  · intro old inv pre choices out run
    obtain ⟨t, v, _, eq, _, _, post⟩ := execution correct pre run
    exact ⟨_, _, eq, (rule.publish old inv choices t v post).1, choices, t, rfl, post⟩
  · rintro old inv _ new result _ ⟨choices, t, _, post⟩
    exact (rule.publish old inv choices t result post).2

/- The first oracle bit models one fallible operation under a mutex.
   On refusal the callee returns the previous byte. On success it
   increments the byte modulo 256 and returns the newly stored value. -/
section Controls

private def increment : Op (Nat × Bool) :=
  Op.checked fun s => .ok ((s.1 + 1) % 256, s.2)

private def counter : Function (Nat × Bool) Nat where
  body := .seq (.branch Prod.snd (.act increment) .skip) (.ret Prod.fst)
  pre input := input.1 < 256
  post input after result :=
    after.1 = (if input.2 then (input.1 + 1) % 256 else input.1) ∧ result = after.1
  total := true

private def program : Program (Nat × Bool) Nat :=
  ⟨fun _ => counter, measureOrder (fun _ => 0)⟩

private theorem verified : AllGoals program := by
  intro i s pre
  obtain ⟨n, b⟩ := s
  cases b <;> simp [program, counter, wp, thenPost, returns, increment, Op.checked]

private inductive Pc where
  | start
  | acquire (cell : Nat)
  | finish (value : Nat)

private def invoke : LockCall (Nat × Bool) Pc Nat where
  id := 0
  enter old oracle := (old, oracle 0)
  content := Prod.fst
  snapshot _ _ := rfl
  resume := .finish

private def spec : Tasks.Spec Pc Nat where
  frame _ pc :=
    match pc with
    | .finish x => x < 256
    | _ => True
  result _ x := x < 256
  cell _ x := x < 256

private def machine : Tasks.Machine Pc Nat Fault where
  wrap _ x y := (x + y) % 256
  dispatch
    | .start => .newCell ⟨.mutex, 0, 255⟩ .acquire
    | .acquire j => .withLock j 0 (invoke.under program)
    | .finish x => .ret x

private theorem checkedCall (t : Nat) : Goals program spec t 0 invoke := by
  refine ⟨rfl, fun _ inv _ => inv, ?_⟩
  rintro old inv choices after result ⟨changed, eq⟩
  change after.1 < 256 ∧ result < 256
  change old < 256 at inv
  rw [eq, changed]
  cases h : choices 0 <;> simp [invoke, h, inv, Nat.mod_lt _ (by decide : 0 < 256)]

example : Tasks.Correct machine spec 0 .start := by
  apply Tasks.sound _ trivial
  intro tag pc frame
  cases pc with
  | start => exact ⟨by change 255 < 256; decide, fun _ => trivial⟩
  | acquire j => exact sound verified (checkedCall tag)
  | finish x => exact frame

example : ¬Goals { program with lookup := fun _ => { counter with total := false } }
    spec 0 0 invoke := by
  intro g
  cases g.total

end Controls

end LockCall

namespace Tasks.Atomic

/-- Atomic fetch-add is available on plain integer cells only. The tag
    selects the word type, including signed and unsigned 128-bit types.
    Ill-typed inputs yield unit, which cannot pass the word refinement. -/
def addWord (types : Tag → Ty) (t : Tag) : Value → Value → Value
  | .scalar (.num a x), .scalar (.num b y) =>
    if a = types t ∧ b = types t then Value.num (types t) ((types t).wrap (x+y))
    else .unit
  | _, _ => .unit

def word (ty : Ty) (v : Value) : Prop :=
  ∃ x, ty.Fits x ∧ v = Value.num ty x

theorem addWord_exact (types : Tag → Ty) (t : Tag) (x y : Int) :
    addWord types t (Value.num (types t) x) (Value.num (types t) y) =
      Value.num (types t) ((types t).wrap (x+y)) := by
  simp [addWord, Value.num]

theorem fetchAddWrap_goals {s : Spec Q Value} {types : Tag → Ty} {caller t : Tag}
    {delta : Int} {k : Value → Q}
    (plain : ∀ v, s.cell t v ↔ word (types t) v)
    (input : (types t).Fits delta)
    (resume : ∀ old, (types t).Fits old → s.frame caller (k (Value.num (types t) old))) :
    goals s caller t (addWord types t) (.fetchAddWrap (Value.num (types t) delta) k) := by
  refine ⟨(plain _).mpr ⟨delta, input, rfl⟩, ?_, ?_⟩
  · intro v valid
    obtain ⟨x, _, rfl⟩ := (plain _).mp valid
    exact (plain _).mpr ⟨_, Ty.wrap_fits _ _, addWord_exact types t x delta⟩
  · intro v valid
    obtain ⟨x, ok, rfl⟩ := (plain _).mp valid
    exact resume x ok

/-- One indivisible step returns the previous word, stores the exact
    wrapped sum specified by ordinary AddWrap, and preserves its type. -/
theorem fetchAddWrap_step [DecidableEq Value] {m : Machine Q Value F}
    {types : Tag → Ty} {r : Pool Q Value} {caller t : Tag} {i : TaskId} {j : CellId}
    {q : Q} {k : Value → Q} {x y : Int} (site : Site)
    (wrapping : m.wrap = addWord types)
    (active : r.tasks.read i = some (.live caller q))
    (dispatch : m.dispatch q = .atomic j t (.fetchAddWrap (Value.num (types t) y) k))
    (found : r.cells.read j = some ⟨.atomic, t, Value.num (types t) x⟩) :
    let sum := (types t).wrap (x + y)
    Step m (.running r) (.running
      ((r.resume i caller (k (Value.num (types t) x))).replaceCell j
        (some ⟨.atomic, t, Value.num (types t) sum⟩))) ∧
    binary site .addWrap (types t) x y = .ok (.num (types t) sum) ∧
    (types t).Fits sum := by
  refine ⟨Step.schedule active ?_, rfl, Ty.wrap_fits _ _⟩
  rw [dispatch]
  have h := Fire.atomic (m := m) (i := i) (tag := caller)
    (op := .fetchAddWrap (Value.num (types t) y) k) found
  simpa only [commit, wrapping, addWord_exact] using h

example : addWord (fun _ => .u128) 0 (Value.num .u128 (2^128-1)) (Value.num .u128 1) =
    Value.num .u128 0 := rfl

example : addWord (fun _ => .i128) 0 (Value.num .i128 (2^127-1)) (Value.num .i128 1) =
    Value.num .i128 (-(2^127)) := rfl

example : ¬word .u64 (addWord (fun _ => .u64) 0 (Value.num .i64 3) (Value.num .u64 1)) := by
  rintro ⟨_, _, eq⟩
  cases eq

end Tasks.Atomic

end Makoto.S1
