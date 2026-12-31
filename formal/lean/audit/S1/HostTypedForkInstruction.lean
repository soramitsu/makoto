import CooperativeCore
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {codes : Codes V} {x : System C V} {cfg : Raw.Config C} {a : Answer V}
    {fid : Nat} {s : Pool V}

/-- The two operations use only their decoded target, the success flag
    and the remaining global ticks. A fork cannot cause a reschedule. -/
def kind (op : Op) := (∃ i, op = .spawn i) ∨ op = .sync .TaskJoin

private theorem instruction {stmt : Stmt} {op : Op} {ad : Raw.Advice}
    (what : kind op) (dec : decode p stmt = op) (paid : ad.failed = false) :
    Raw.locking stmt = false ∧
      Raw.plan p {ad with switches := switches op} stmt =
        (if switches op then .switch else .next) := by
  subst op
  cases tag : stmt.kind <;> simp only [decode,tag,kind] at what <;>
    try simp at what
  all_goals try simp [Raw.locking,Raw.plan,tag,decode,switches,paid]
  all_goals
    rename_i callee _ _
    cases callee
    simp only at what
    split at what <;> try simp at what
    rename_i fn entry
    cases body : fn.body <;> simp only [body] at what <;> try simp at what
    cases intrinsic : fn.intrinsic <;> simp only [intrinsic] at what <;> try simp at what
    rename_i builtin
    cases builtin <;> try simp at what
    all_goals try simp [Raw.invoke,entry,body]
    all_goals rename_i host; cases host <;> simp at what

def event (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (s : Pool V)
    (cfg : Raw.Config C) (a : Answer V) :=
  Raw.step cur p b (advise s a (command cur p cfg)) {cfg with ticks := s.spent}

theorem issued (what : kind (command cur p cfg)) (paid : a.localStep.failed = false)
    (room : s.spent + 1 ≤ b.steps) :
    let e := event cur p b s cfg a
    e.state.ticks = s.spent + 1 ∧
    (if switches (command cur p cfg) then e.status = .switched ∧ e.mark = .yield
      else e.status = .running) := by
  unfold event
  cases stack : cfg.live.stack with
  | nil => simp [kind,command,stack] at what
  | cons head tail =>
    cases head with
    | loop => simp [kind,command,stack] at what
    | block c =>
      cases fetched : cur.fetch c with
      | none => simp [kind,command,stack,fetched] at what
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [command,stack,fetched,Option.map_some,Option.getD_some] at what ⊢
        have proof := instruction (p := p)
          (ad := {a.localStep with moreTasks := !(liveOthers s).isEmpty}) what rfl paid
        simp only [Raw.step,Raw.dispatch,stack,fetched,Raw.fetch,proof.1,
          Bool.false_and,Bool.false_eq_true,↓reduceIte,gt_iff_lt,Nat.not_lt.mpr room]
        have plan : Raw.plan p (advise s a (decode p stmt)) stmt = _ := proof.2
        rw [plan]
        cases switches (decode p stmt) <;> simp [Raw.act]

#print axioms issued
end Makoto.S1.Cooperative.Network.Typed.Fork
