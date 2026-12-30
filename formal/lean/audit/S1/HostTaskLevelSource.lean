import HostTaskStratified

/-! Every pending and live continuation belongs to its own decoded
    procedure. A loop carries both blocks, even when its current phase
    has just discarded one of them. -/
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

def Part (root : Raw.Block) : Cont Window → Prop
  | .block w => Inside root w.body
  | .loop loop _ _ => Inside root loop.head ∧ Inside root loop.body

def Parts (root : Raw.Block) (k : Spine Window) : Prop :=
  ∀ c ∈ k, Part root c

def ComesFrom (p : Schema.Program) (i : Nat) (root : Raw.Block) : Prop :=
  ∃ f, p.fns[i]? = some f ∧ f.body = some root

def FrameCode (p : Schema.Program) (v : Raw.Frame Window) : Prop :=
  ∃ root, ComesFrom p v.fid root ∧ Parts root v.stack

def Sourced (p : Schema.Program) (s : Raw.Config Window) : Prop :=
  FrameCode p s.live ∧ ∀ v ∈ s.saved, FrameCode p v

def Selected (p : Schema.Program) (root : Raw.Block) : Raw.Op → Prop
  | .enter xs => Inside root xs
  | .loop loop => Inside root loop.head ∧ Inside root loop.body
  | .call fid _ _ xs => ComesFrom p fid xs
  | _ => True

theorem Parts.head (h : Parts root (c :: k)) : Part root c := h c (.head _)
theorem Parts.tail (h : Parts root (c :: k)) : Parts root k := fun _ m => h _ (.tail _ m)
theorem Parts.cons (h : Parts root k) (hc : Part root c) : Parts root (c :: k) := by
  intro y hy
  rcases List.mem_cons.mp hy with eq|here
  · exact eq ▸ hc
  exact h y here

theorem Parts.jump {d : Nat} {leave : Bool} (h : Parts root k)
    (ok : Raw.unwind leave d k = .ok out) : Parts root out := by
  obtain ⟨before,l,phase,first,after,rfl,_,_,rfl⟩ := Raw.target ok
  have lasts : Parts root (.loop l phase first :: after) :=
    fun _ m => h _ (List.mem_append_right before m)
  split
  · exact lasts.tail
  exact lasts.tail.cons lasts.head

theorem ComesFrom.start {locked : Bool} (h : ComesFrom p i root) :
    FrameCode p (Raw.start Raw.machine i root locked) := by
  have nil : Parts root [] := by simp [Parts]
  exact ⟨root,h,nil.cons (show Inside root root from .top)⟩

theorem Sourced.begin (init : Raw.beginAt Raw.machine p i = some s) : Sourced p s := by
  unfold Raw.beginAt at init
  cases h : p.fns[i]? with
  | none => simp [h] at init
  | some f =>
    cases code : f.body with
    | none => simp [h,code] at init
    | some root =>
      simp [h,code] at init
      subst s
      exact ⟨ComesFrom.start ⟨f,h,code⟩,fun _ m => by cases m⟩

theorem selectedCall (lock : Bool) : Selected p root (Raw.invoke p a i lock) := by
  unfold Raw.invoke
  split
  · trivial
  split
  · trivial
  next f found =>
    split
    next code body => exact ⟨f,found,body⟩
    split <;> trivial

theorem selectedPlan {st : Stmt} (up : Inside root xs) (here : st ∈ xs) :
    Selected p root (Raw.plan p a st) := by
  obtain ⟨kind,site,span⟩ := st
  cases kind <;> simp only [Raw.plan]
  case If =>
    split
    · trivial
    exact Inside.branch up here (by split <;> simp)
  case While =>
    exact ⟨Inside.loop up here (.inl rfl), Inside.loop up here (.inr rfl)⟩
  case Switch =>
    split
    · trivial
    split
    next arm hit => exact Inside.choice up here (List.mem_of_getElem? hit)
    trivial
  case Call => exact selectedCall _
  case WithLock => exact selectedCall _
  all_goals try unfold Raw.atom
  all_goals repeat' first | trivial | split

#print axioms Sourced.begin
#print axioms Parts.jump
#print axioms selectedPlan
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
