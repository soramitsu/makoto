import HostFlowControl

/-! A suspended caller names the static continuation required on return.
    The current function may itself be an entry with external loans.
    Each suspended frame keeps its ticket types and slice lengths. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Origin where
  fn : Func
  args : List Full.Value

def Origin.lengths (root : Origin) (p : Schema.Program) (s : Calls.State) : Prop :=
  ∀ k ∈ Calls.mutsOf root.fn, ∀ d, root.fn.locals[k]? = some d → sliced p d.ty = true →
    ∃ v, s.live.store.locals[k]? = some v ∧ v.children.length = Calls.sizes root.args k

def Stacked (allows : Nat → Bool) (root : Origin) (p : Schema.Program) :
    Func → (Nat → Nat) → Calls.Targets → Option Nat → List (Raw.Frame Window) → List Calls.Act → Prop
  | f,L,_,_,[],[] => root.fn = f ∧ Calls.sizes root.args = L
  | f,L,back,dst,c::cs,a::as' =>
    ∃ g st M, accepts p g allows = true ∧ Calls.Stands p g a ∧
      (dest p g allows c.stack).next st ∧
      TicketTypes g a.store ∧ Calls.Sized p g M a.store ∧ Calls.Waits p g f L a back dst st ∧
      Stacked allows root p g M a.back a.dst cs as'
  | _,_,_,_,_,_ => False

structure Active (allows : Nat → Bool) (root : Origin) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (c : Raw.Config Window) (m : Calls.State) : Prop where
  good : accepts p f allows = true
  synced : Calls.Synced b c m
  standing : Calls.Stands p f m.live
  below : ∃ L, Calls.Sized p f L m.live.store ∧ Stacked allows root p f L m.live.back m.live.dst c.saved m.saved
  checked : ∃ st, StaticSite.Frame p f (Calls.viewsOf f) st m ∧ (dest p f allows c.live.stack).next st

def Inv (allows : Nat → Bool) (root : Origin) (p : Schema.Program) (b : Raw.Budget)
    (c : Raw.Config Window) (m : Calls.State) : Prop := ∃ f, Active allows root p f b c m

def Ends (allows : Nat → Bool) (root : Origin) (p : Schema.Program) (b : Raw.Budget) (c : Raw.Config Window)
    {obs : Machine.Obs} (d : Machine.Change obs) : Prop :=
  Calls.shape p d.data.calls = true ∧
    (((Raw.step machine p b d.advice c).status = .running ∧ d.result = none ∧
      Inv allows root p b (Raw.step machine p b d.advice c).state d.data.calls) ∨
     ((Raw.step machine p b d.advice c).status = .returned ∧
      ∃ v, d.result = some v ∧ Calls.finish p d.data.calls v = true ∧
        root.lengths p d.data.calls))

/-- A depth stop must be a fetched direct call to an allowed slot. -/
def AtCall (allows : Nat → Bool) (c : Raw.Config Window) : Prop :=
  ∃ x k dst i args ghosts site span next, c.live.stack = .block x :: k ∧ allows i = true ∧
    machine.fetch x = some (⟨.Call dst (.Fn i) args ghosts,site,span⟩,next)

theorem isolated (c : Raw.Config Window) : ¬ AtCall (fun _ => false) c := by simp [AtCall]

def Checked {α : Type} (allows : Nat → Bool) (c : Raw.Config Window) (m : Calls.State) (x : X α) (P : α → Prop) : Prop :=
  match x with
  | .ok d => P d
  | .error why => Static.Named why ∨ (why = .limit ∧ m.room = 0 ∧ AtCall allows c)

variable {allows : Nat → Bool} {root : Origin} {p : Schema.Program} {f : Func} {m : Calls.State} {c : Raw.Config Window}
  {u : St} {b : Raw.Budget} {obs : Machine.Obs}

theorem continues (inv : Active allows root p f b c m) {out : Store} {w : Effects.World} {rs : Machine.Tape obs}
    {adv : Raw.Advice} {k : Raw.Spine Window} {n : Nat} {waited : Bool}
    (eq : (Raw.step machine p b adv c).status = .running ∧
      (Raw.step machine p b adv c).state =
        {c with live := {c.live with stack := k, waited := waited}, ticks := n})
    (live : StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put m out))
    (fixed : Calls.Fixed p f m.live.store out)
    (ok : Meets p f u (dest p f allows k).next) :
    Ends allows root p b c (obs := obs) {data := ⟨Machine.put m out,w,rs⟩,advice := adv} := by
  obtain ⟨L,long,below⟩ := inv.below
  obtain ⟨st,sub,next⟩ := ok
  refine ⟨live.shape,.inl ⟨eq.1,rfl,?_⟩⟩
  rw [eq.2]
  exact ⟨f,inv.good,inv.synced,⟨inv.standing.fn,inv.standing.views,inv.standing.back⟩,⟨L,long.fixed fixed,below⟩,
    st,⟨live.active,live.shared,live.shape,sub _ live.model,live.tickets⟩,next⟩

#print axioms continues
end Makoto.S1.HostLive.StaticFlow
