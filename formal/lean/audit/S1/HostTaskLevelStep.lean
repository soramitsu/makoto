import HostTaskLevelSource

/-! Preserve the source invariant through every raw instruction,
    including pre-lock waits, folded calls and arbitrary loop unwinds. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {s z : Raw.Config Window} {a : Advice} {v : Raw.Frame Window}
    {k out : Spine Window} {c : Cont Window} {root : Raw.Block} {l : Raw.Loop}

variable {op : Raw.Op} {w : Raw.Window} {phase : Raw.Phase} {fresh : Bool}

def Callers (p : Schema.Program) (s : Raw.Config Window) :=
  ∀ v ∈ s.saved, FrameCode p v

theorem act {b : Raw.Budget} (found : ComesFrom p s.live.fid root)
    (h : Parts root s.live.stack) (saved : Callers p s) (sel : Selected p root op) :
    Sourced p (Raw.act Raw.machine b s op).state := by
  have stays : Sourced p s := ⟨⟨root,found,h⟩,saved⟩
  cases op <;> simp only [Raw.act]
  case enter => exact ⟨⟨root,found,h.cons sel⟩,saved⟩
  case loop => exact ⟨⟨root,found,h.cons sel⟩,saved⟩
  case jump =>
    split
    next k ok => exact ⟨⟨root,found,h.jump ok⟩,saved⟩
    exact stays
  case call =>
    split
    · exact stays
    refine ⟨ComesFrom.start sel,?_⟩
    intro u m
    rcases List.mem_cons.mp m with rfl|mem
    · exact stays.1
    exact saved _ mem
  case ret =>
    split
    · exact stays
    next u more eq =>
      unfold Callers at saved
      rw [eq] at saved
      exact ⟨saved u (.head _),fun _ m => saved _ (.tail _ m)⟩
  all_goals exact stays

theorem fetch (found : ComesFrom p s.live.fid root)
    (stack : s.live.stack = .block w :: k)
    (h : Parts root (.block w :: k)) (saved : Callers p s) :
    Sourced p (Raw.fetch Raw.machine p b a s k (Raw.machine.fetch w)).state := by
  cases read : Raw.machine.fetch w with
  | none => exact ⟨⟨root,found,h.tail⟩,saved⟩
  | some pair =>
    obtain ⟨st,next⟩ := pair
    change (w.body[w.pc]?).map _ = _ at read
    obtain ⟨st,hit,eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    simp only [Raw.fetch]
    split
    · exact ⟨⟨root,found,stack.symm ▸ h⟩,saved⟩
    split
    · exact ⟨⟨root,found,h.tail.cons h.head⟩,saved⟩
    exact act found (h.tail.cons h.head) saved
      (selectedPlan h.head (List.mem_of_getElem? hit))

theorem loopPhase (found : ComesFrom p s.live.fid root)
    (stack : s.live.stack = .loop l phase fresh :: k)
    (h : Parts root (.loop l phase fresh :: k)) (saved : Callers p s) :
    Sourced p (Raw.phaseStep Raw.machine b a s k l phase).state := by
  have stays : Parts root s.live.stack := stack.symm ▸ h
  have pair : Inside root l.head ∧ Inside root l.body := h.head
  cases phase <;> simp only [Raw.phaseStep]
  case top =>
    split
    · exact ⟨⟨root,found,stays⟩,saved⟩
    exact ⟨⟨root,found,(h.tail.cons (c := .loop l .head false) pair).cons pair.1⟩,saved⟩
  case head =>
    split
    · exact ⟨⟨root,found,stays⟩,saved⟩
    split
    · exact ⟨⟨root,found,(h.tail.cons (c := .loop l .body false) pair).cons pair.2⟩,saved⟩
    exact ⟨⟨root,found,h.tail⟩,saved⟩
  case body => exact ⟨⟨root,found,h.tail.cons pair⟩,saved⟩

theorem Sourced.step (src : Sourced p s) :
    Sourced p (Raw.step Raw.machine p b a s).state := by
  obtain ⟨root,found,h⟩ := src.1
  unfold Raw.step
  cases stack : s.live.stack with
  | nil => exact src
  | cons cont k =>
    rw [stack] at h
    cases cont with
    | block w => exact fetch found stack h src.2
    | loop l phase fresh => exact loopPhase found stack h src.2

#print axioms act
#print axioms fetch
#print axioms loopPhase
#print axioms Sourced.step
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
