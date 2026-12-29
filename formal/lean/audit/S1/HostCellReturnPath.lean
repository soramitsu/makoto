import HostCellArguments

/-! Raw control after the first worker request. At the qualified entry's
    original budget the caller cannot execute its next instruction. Give
    the remaining instructions an explicit two-tick extension, starting
    at that cursor, and preserve the original exhausted state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

abbrev Config := Raw.Config Raw.Window
abbrev Task := Option Tasks.TaskId

def longer : Raw.Budget := {root.budget with steps := root.budget.steps + 2}

def nextSite (j : Task) := if j.isSome then 59 else 58

def before (j : Task) : List Nat := if j.isSome then [55,56,0] else [55,57]
def later (j : Task) : List Nat := if j.isSome then [59,60,0,0,32] else [58,0,59]
def advice (j : Task) (site : Nat) : Raw.Advice :=
  if site == 55 || site == 59 then {arm := if j.isSome then 0 else 1} else {}

/-- Match both switch operands and patterns on the actual cursor.
    Body instructions are checked again at each executed position. -/
private def optional : Stmt → Bool
  | ⟨.Switch (.Move 35)
      [⟨.Bind 1 [some 36],[⟨.Let 37 (.Variant 4 0 [.Move 36]),56,_⟩]⟩,
       ⟨.None,[⟨.Let 38 (.Struct 3 []),57,_⟩,⟨.Let 37 (.Variant 4 1 [.Copy 38]),58,_⟩]⟩],55,_⟩ => true
  | _ => false

private def result : Stmt → Bool
  | ⟨.Switch (.Move 37)
      [⟨.Bind 0 [some 39],[⟨.Call none (.Fn 36) [.Value (.Move 39)] [],60,_⟩]⟩,
       ⟨.Bind 1 [none],[⟨.Call (some 40) (.Fn 28) [.Value (.Copy 27)] [],61,_⟩,
         ⟨.Let 41 (.Use (.Copy 40)),62,_⟩,
         ⟨.Call (some 42) (.Fn 21) [.Shared ⟨17,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [],63,_⟩,
         ⟨.Let 43 (.Use (.Copy 42)),64,_⟩]⟩],59,_⟩ => true
  | _ => false

private def bodyOp : Stmt → Option Nat
  | ⟨.Let 37 (.Variant 4 0 [.Move 36]),56,_⟩ => some 56
  | ⟨.Let 38 (.Struct 3 []),57,_⟩ => some 57
  | ⟨.Let 37 (.Variant 4 1 [.Copy 38]),58,_⟩ => some 58
  | ⟨.Call none (.Fn 36) [.Value (.Move 39)] [],60,_⟩ => some 60
  | ⟨.Call (some 40) (.Fn 28) [.Value (.Copy 27)] [],61,_⟩ => some 61
  | _ => none

def op (x : Stmt) : Option Nat :=
  if optional x then some 55 else if result x then some 59 else bodyOp x

def here : Raw.Spine Raw.Window → Option Nat
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (x,_) => op x
    | none => some 0
  | .loop l .body false :: _ => if l.site == 32 then some 32 else none
  | _ => none

def walk (p : Schema.Program) (b : Raw.Budget) (j : Task) : List Nat → Config → Option Config
  | [],c => some c
  | i::xs,c => do
    guard (here c.live.stack == some i && !spent Raw.machine b c)
    let e := Raw.step Raw.machine p b (advice j i) c
    guard (e.status == .running)
    walk p b j xs e.state

inductive Trace (p : Schema.Program) (b : Raw.Budget) (j : Task) : List Nat → Config → Config → Prop where
  | done (c) : Trace p b j [] c c
  | step {c t i xs}
      (atSite : here c.live.stack = some i)
      (room : spent Raw.machine b c = false)
      (active : (Raw.step Raw.machine p b (advice j i) c).status = .running)
      (tail : Trace p b j xs (Raw.step Raw.machine p b (advice j i) c).state t) :
      Trace p b j (i::xs) c t

def finished (j : Task) (c : Config) : Bool :=
  if j.isSome then
    match c.live.stack with
    | [.loop l .top false,.block outer] => l.site == 32 && outer.pc == 22
    | _ => false
  else here c.live.stack == some 61

def check (p : Schema.Program) (j : Task) (c : Config) : Option (Config × Config) := do
  let atLimit ← walk p root.budget j (before j) c
  guard (atLimit.ticks == 64 && here atLimit.live.stack == some (nextSite j) &&
    spent Raw.machine root.budget atLimit)
  let attempted := Raw.step Raw.machine p root.budget (advice j (nextSite j)) atLimit
  guard (attempted.status == .abort .steps)
  let final ← walk p longer j (later j) atLimit
  guard (final.ticks == 66 && finished j final)
  return (atLimit,final)

variable {p : Schema.Program} {b : Raw.Budget} {j : Task} {c stop final : Config} {xs : List Nat}

theorem traced (ok : walk p b j xs c = some final) : Trace p b j xs c final := by
  induction xs generalizing c with
  | nil =>
    simp only [walk,Option.some.injEq] at ok
    subst final
    exact .done _
  | cons i xs ih =>
    simp only [walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
    obtain ⟨_,⟨atSite,room⟩,_,active,tail⟩ := ok
    exact .step atSite room active (ih tail)

structure Path (p : Schema.Program) (j : Task) (c stop final : Config) : Prop where
  first : Trace p root.budget j (before j) c stop
  ticks : stop.ticks = 64
  blocked : here stop.live.stack = some (nextSite j)
  spent : Raw.Full.spent Raw.machine root.budget stop = true
  rejected : (Raw.step Raw.machine p root.budget (advice j (nextSite j)) stop).status = .abort .steps
  extended : Trace p longer j (later j) stop final
  endTicks : final.ticks = 66
  endpoint : finished j final = true

theorem checked (ok : check p j c = some (stop,final)) : Path p j c stop final := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,first,_,⟨⟨ticks,site⟩,spent⟩,_,refused,_,last,_,⟨cost,endAt⟩,rfl,rfl⟩ := ok
  exact ⟨traced first,ticks,site,spent,refused,traced last,cost,endAt⟩

theorem Path.close (h : Path p none c stop final) :
    ∃ w rest x next, final.live.stack = .block w :: rest ∧ Raw.machine.fetch w = some (x,next) ∧
      x = ⟨.Call (some 40) (.Fn 28) [.Value (.Copy 27)] [],61,x.span⟩ := by
  have seen : here final.live.stack = some 61 := beq_iff_eq.mp h.endpoint
  unfold here at seen
  split at seen <;> try contradiction
  · rename_i w rest stack
    split at seen <;> try contradiction
    rename_i x next fetch
    refine ⟨w,rest,x,next,stack,fetch,?_⟩
    unfold op at seen
    split at seen <;> try contradiction
    split at seen <;> try contradiction
    unfold bodyOp at seen
    split at seen <;> cases seen
    rfl
  · split at seen <;> contradiction

theorem Path.detached {i : Tasks.TaskId} (h : Path p (some i) c stop final) :
    ∃ l body, final.live.stack = [.loop l .top false,.block ⟨body,22⟩] ∧ l.site = 32 := by
  have seen := h.endpoint
  simp only [finished,Option.isSome_some,if_true] at seen
  split at seen <;> try contradiction
  rename_i l outer stack
  obtain ⟨site,pc⟩ := Bool.and_eq_true_iff.mp seen
  exact ⟨l,outer.body,by rw [← beq_iff_eq.mp pc]; exact stack,beq_iff_eq.mp site⟩

#print axioms checked
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
