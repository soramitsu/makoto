import CooperativeCore
import WindowsScheduleTransit

/-! Keep every stack, wait, lock, cell and observation. Only the seed
    is hidden. All scheduler choices operate on the actual result of
    the decoded instruction, with the global tick count installed. -/
namespace Makoto.S1.Cooperative.Network.Explore
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type}

def hide (s : System C V) : System C V := {s with pool := reset s.pool}

variable [DecidableEq V]

def commits (cur : Raw.Cursor C) (p : Program) (c : Codes V) (s : System C V)
    (a : Answer V) (op : Op) (e : Raw.Event C) : List (System C V) :=
  (moves c {s.pool with spent := e.state.ticks} a op e.status e.mark).map
    fun out => ⟨out,stacks cur p s op out e⟩

theorem commit_mem (cur : Raw.Cursor C) (p : Program) (c : Codes V) (s : System C V)
    (a : Answer V) (op : Op) (e : Raw.Event C) :
    hide (commit cur p c s a op e) ∈ commits cur p c (hide s) a op e := by
  refine List.mem_map.mpr ⟨_,transit_mem c {s.pool with spent := e.state.ticks}
    a op e.status e.mark,?_⟩
  rfl

def successors (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (a : Answer V) : List (System C V) :=
  match s.pool.stop with
  | .live =>
    match s.stack s.pool.current.id with
    | none => [{s with pool := invalid s.pool}]
    | some x =>
      let op := command cur p x
      let e := Raw.step cur p b (advise s.pool a op) {x with ticks := s.pool.spent}
      commits cur p c s a op e
  | _ => [s]

theorem tick_mem (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (a : Answer V) :
    hide (tick cur p b c s a) ∈ successors cur p b c (hide s) a := by
  have same : (hide s).pool.stop = s.pool.stop := rfl
  have access : (hide s).stack (hide s).pool.current.id = s.stack s.pool.current.id := rfl
  simp only [tick,successors,same,access]
  cases s.pool.stop <;> try exact List.mem_singleton_self _
  cases s.stack s.pool.current.id with
  | none => exact List.mem_singleton_self _
  | some x =>
    exact commit_mem cur p c s a (command cur p x)
      (Raw.step cur p b (advise s.pool a (command cur p x)) {x with ticks := s.pool.spent})

#print axioms commit_mem
#print axioms tick_mem
end Makoto.S1.Cooperative.Network.Explore
