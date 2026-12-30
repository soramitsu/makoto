import HostProjectedCalleeScan

/-! The same induction proves existence, a uniform cost bound,
    and the exact emitted equation for the delivered value. It relies on
    the allocation interpreter's four-way progress classification. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {α : Type} (T : Lengths.Tracker α) {facts : α × Stack}
    {paths : List Post.Path} {fuel : Nat}

def Describes (root : Func) (args : List Full.Value) (paths : List Post.Path) (v : Full.Value) : Prop :=
  root.ensures = [] ∨ ∃ path ∈ paths, Goal.image v = Goal.inputs args path.parameter

theorem propagate {ys : List Post.Path} (sub : ys ⊆ paths)
    (hit : Describes root args ys v) : Describes root args paths v := by
  rcases hit with empty|⟨path,mem,eq⟩
  · exact .inl empty
  exact .inr ⟨path,sub mem,eq⟩

theorem run [Goal.Meaning] (pre : Goal.Requires p root a.args)
    (table : CallsFlow.Family p ids) (ready : CallsFlow.Ready p ids root a c m)
    (stock : fuel ≤ m.stock.length) (known : Known T a.args m.host.calls facts)
    (priced : price p n c hint = some r) (space : Room a.budget fuel c r)
    (marked : Holds m.host.calls.live.store hint)
    (checked : generate T p root n c hint facts = some paths) :
    ∃ ans, drive machine (engine obs a.oracle) p root a.budget fuel c m = .success ans ∧
      ans.history.length ≤ r ∧ Static.Has p false root.ret ans.value ∧
      Describes root a.args paths ans.value := by
  induction n generalizing c m r fuel facts hint paths with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨pos,possible⟩ := positive priced
    have paid := space.paid pos
    have work := space.work
    have height := space.stack
    have time := space.time
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases CallsFlow.progress table ready paid (by omega) with
      | depth limit _ _ => omega
      | fault bad _ =>
        exact (noBounds T pre ready known (selected T (b := false) checked (by simp)).1 bad).elim
      | @go d step nextReady =>
        have used := budget (Live.more step (.here _ _))
        obtain ⟨after,k,_,child,room⟩ := down priced space marked step
        obtain ⟨_,b,allowed,agrees⟩ := events marked step.1 possible
        have aligned : Raw.step machine p a.budget d.advice c = next p c b :=
          (Controls.fits (by omega) (by omega)).trans agrees
        obtain ⟨ys,more,sub⟩ := running T checked allowed (by rw [← aligned]; exact step.2.2.1)
        rw [← aligned] at more
        obtain ⟨ans,tail,bound,typed,post⟩ := ih (fuel := fuel) nextReady (by omega)
          (keep T known step.1) child room after more
        refine ⟨{ans with choices := d.advice :: ans.choices,history := d.data :: ans.history},
          ?_,?_,typed,propagate sub post⟩
        · rw [drive]
          simp only [paid,Bool.false_eq_true,if_false,step.1,step.2.1,if_true,
            step.2.2.1,step.2.2.2,tail,Full.Outcome.before]
        change ans.history.length+1 ≤ r
        omega
      | @done z v event shape returned final typed =>
        have exit : (next p c false).status = .returned := by
          rw [Controls.fits (p := p) (c := c) (b := a.budget) (by omega) (by omega)] at returned
          exact returned
        have well : (engine obs a.oracle).shape p root z = true := shape
        have good : (engine obs a.oracle).finish p root z v = true := final
        refine ⟨⟨(Raw.step machine p a.budget {} c).state,z,v,[{}],[z]⟩,?_,pos,typed,?_⟩
        · rw [drive]
          simp only [paid,Bool.false_eq_true,if_false,event,well,if_true,returned,good]
        rcases finished T checked exit with nil|⟨path,mem,hit⟩
        · exact .inl nil
        exact .inr ⟨path,mem,Post.delivered hit known.2.1 event rfl⟩

#print axioms propagate
#print axioms run
end Makoto.S1.HostReserve.Projected.Callee
