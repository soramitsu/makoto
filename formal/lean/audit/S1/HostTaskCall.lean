import HostTaskSound

/-! A verified entry can resume a scheduler continuation. The scheduler
    can handle limits explicitly or require a return above both thresholds.
    Only the called function's own promises may be used by the caller. -/
namespace Makoto.S1.HostReserve.VC.Scheduled
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {Q V : Type} {p : Schema.Program} {obs : Obs} {q : Q} {tag : Tasks.Tag}

variable {D : Driver Q V obs} {S : Spec Q V} {f : Func} {b : Raw.Budget}
  {c : Control} {s : State} {n : Nat} {limit : Bool}

open Raw.Full.Goal
variable [Raw.Full.Goal.Meaning] {a : Input} {code : Raw.Block}

def delivers (p : Schema.Program) (D : Driver Q V obs) (S : Spec Q V)
    (tag : Tasks.Tag) (q : Q) (f : Func) (args : List Raw.Full.Value) :=
  ∀ c (s : State) v, Promises p f args s.calls.live.store v →
    allowed D S tag q (.returned c {s with stock := []} v)

theorem invoke (idx : p.fns[a.fid]? = some f)
    (next : delivers p D S tag q f a.args)
    (stop : limit = true → allowed D S tag q .limit)
    (run : satisfies p a obs limit (Bound.visiblePost (Package.promises a.args))) :
    ready p D S tag q a := by
  refine ⟨limit,stop,functionIff.mpr ?_⟩
  obtain ⟨depth,g,c,m,at',first,prep,all⟩ := run
  rw [idx] at at'
  cases at'
  refine ⟨depth,f,c,m,idx,first,prep,fun o rs => ?_⟩
  specialize all o rs
  dsimp only at all ⊢
  cases out : HostReserve.enter p (actual a o rs) with
  | rejected => rw [out] at all; exact all
  | success result =>
    rw [out] at all
    exact ⟨all.1,next _ (snapshot result.memory) _ all.2.1,all.2.2⟩

structure Entry (p : Schema.Program) (f : Func) (a : Input) : Prop where
  idx : p.fns[a.fid]? = some f
  body : ∃ code, f.body = some code
  args : Static.Admissible p f a.args
  pre : Requires p f a.args

theorem callSafe (ok : Package.AllGoals p a.next) (entry : Entry p f a)
    (pos : 0 < a.budget.depth) (next : delivers p D S tag q f a.args)
    (stop : allowed D S tag q .limit) : ready p D S tag q a := by
  obtain ⟨code,body⟩ := entry.body
  have run := (Package.equivalent.mp ok a.fid f code entry.idx body a.args
    entry.args entry.pre a.input).1 a.budget pos obs a.world
  exact invoke (limit := true) entry.idx next (fun _ => stop) (run.1 a.fuel)

theorem callTotal (ok : Package.AllGoals p a.next) (entry : Entry p f a)
    (finite : f.mayDiverge = false) (next : delivers p D S tag q f a.args) :
    ∃ d steps, ∀ (b : Raw.Budget), 0 < b.depth → d ≤ b.depth → steps ≤ b.steps →
      ∀ n, Bound.threshold b ≤ n → ready p D S tag q {a with budget := b, fuel := n} := by
  obtain ⟨code,body⟩ := entry.body
  obtain ⟨d,t,run⟩ := (Package.equivalent.mp ok a.fid f code entry.idx body a.args
    entry.args entry.pre a.input).2 finite
  refine ⟨d,t,fun b pos high time n fuel => ?_⟩
  exact invoke (a := {a with budget := b, fuel := n}) (limit := false) entry.idx next
    (by simp) ((run b pos high time obs a.world).2 rfl n fuel)

#print axioms callSafe
#print axioms callTotal
end Makoto.S1.HostReserve.VC.Scheduled
