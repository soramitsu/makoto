import HostTaskPayment

/-! Connect an actual spawn cursor to the level check. The current
    block may be nested through any number of branches, loop heads,
    loop bodies or switch arms of the decoded declaration. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}

inductive Inside (root : List Stmt) : List Stmt → Prop where
  | top : Inside root root
  | branch {xs left right body : List Stmt} {cond : Schema.Operand} {site : Nat} {span : Span}
      (up : Inside root xs) (atIf : Stmt.mk (.If cond left right) site span ∈ xs)
      (which : body = left ∨ body = right) : Inside root body
  | loop {xs head body part : List Stmt} {cond : Schema.Operand} {inv : List Clause} {dec : List Schema.Spec}
      {unroll : Bool} {site : Nat} {span : Span} (up : Inside root xs)
      (atLoop : Stmt.mk (.While head cond inv dec body unroll) site span ∈ xs)
      (which : part = head ∨ part = body) : Inside root part
  | choice {xs : List Stmt} {cond : Schema.Operand} {arms : List SwitchArm} {arm : SwitchArm}
      {site : Nat} {span : Span} (up : Inside root xs)
      (atSwitch : Stmt.mk (.Switch cond arms) site span ∈ xs)
      (which : arm ∈ arms) : Inside root arm.body

theorem Inside.contains {root : List Stmt} (nested : Inside root xs)
    (hit : edge ∈ links xs) : edge ∈ links root := by
  induction nested with
  | top => exact hit
  | branch _ current choice ih =>
    apply ih
    refine statement current ?_
    simp only [atSite,List.mem_append]
    rcases choice with rfl|rfl
    · exact .inl hit
    exact .inr hit
  | loop _ current choice ih =>
    apply ih
    refine statement current ?_
    simp only [atSite,List.mem_append]
    rcases choice with rfl|rfl
    · exact .inl hit
    exact .inr hit
  | choice _ current arm ih =>
    apply ih
    refine statement current ?_
    simp only [atSite]
    exact caseArm arm hit

variable {q child : Node obs} {cur next : Raw.Window} {tail : Raw.Spine Raw.Window}
    {args : List Schema.Operand} {dst site : Nat} {span : Span}

theorem fromWindow (atF : p.fns[procedure q]? = some f) (body : f.body = some xs)
    (nested : Inside xs cur.body) (read : Raw.machine.fetch cur =
      some (⟨.Spawn dst (procedure child) args,site,span⟩,next)) :
    Launch p q child := by
  have here : Stmt.mk (.Spawn dst (procedure child) args) site span ∈ cur.body := by
    change (cur.body[cur.pc]?).map _ = _ at read
    obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    exact List.mem_of_getElem? found
  refine ⟨f,site,atF,?_⟩
  simp only [edges,body,Option.getD_some]
  exact nested.contains (statement here (by simp [atSite]))


theorem tick (stack : q.ctrl.live.stack = .block cur :: tail)
    (read : Raw.machine.fetch cur = some (⟨.Spawn dst i args,site,span⟩,next))
    (room : q.ctrl.ticks < b.steps) (advice : Raw.Advice) :
    (Raw.step Raw.machine p b advice q.ctrl).state.ticks = q.ctrl.ticks + 1 := by
  simp [Raw.step,Raw.dispatch,stack,Raw.fetch,read,Raw.locking,Raw.plan,
    show ¬ q.ctrl.ticks + 1 > b.steps by omega]
  cases advice.failed <;> cases advice.switches <;> rfl

theorem launchMoves (atF : p.fns[procedure q]? = some f) (body : f.body = some xs)
    (nested : Inside xs cur.body) (stack : q.ctrl.live.stack = .block cur :: tail)
    (read : Raw.machine.fetch cur = some (⟨.Spawn dst (procedure child) args,site,span⟩,next))
    (room : q.ctrl.ticks < b.steps) (k : Option Tasks.TaskId → Node obs)
    (same : ∀ j, procedure (k j) = procedure q)
    (advance : ∀ j, ∃ advice, (k j).ctrl = (Raw.step Raw.machine p b advice q.ctrl).state)
    (m : Driver obs) : moves p b m q (.spawn (procedure child) child k) := by
  refine ⟨fromWindow atF body nested read,?_⟩
  intro j
  obtain ⟨advice,after⟩ := advance j
  refine ⟨room,?_,.inl (same j).symm⟩
  rw [after,tick stack read room]
  exact Nat.lt_succ_self _

#print axioms tick
#print axioms launchMoves
#print axioms Inside.contains
#print axioms fromWindow
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
