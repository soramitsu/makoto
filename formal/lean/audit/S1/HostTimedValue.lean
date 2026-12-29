import HostValueAction
import HostTimedChild

/-! A one-argument call to an ordinary value function. Retain its
    numerical bound and resume the actual post-operand caller store. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g : Func} {slots : List Nat}
  {i j dst site n : Nat} {op : Schema.Operand} {sp : Schema.Span} {x next : Window}
  {spine : Raw.Spine Window} {s : Store} {b : Raw.Budget} {input : Calls.Oracle}
  {obs : Machine.Obs} {w : Effects.World} {root : Origin}
  {I : Continue Window} {Q : Machine.Goal Window}
  {code : Block} {rows : List Goal.Obligation}

theorem timedValueStep {N high : Nat} (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains root p b (pos i x n spine) (Calls.boot f i s b input))
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) [.Value op] [],site,sp⟩,next))
    (fn : p.fns[j]? = some g) (decl : Calls.declared p g = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Value⟩])
    (finite : g.mayDiverge = false)
    (body : g.body = some code)
    (checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p)
    (uniform : ∀ v, Goal.Suits p g [v] → Goal.Requires p g [v] →
      Bound p g [.block (machine.start code)] (Goal.loaded g [v]) N)
    (room : n+1+N ≤ high)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs)
    (resume : ∀ data t, Full.readOperand s op = some (data,t) → Goal.Requires p g [data] ∧
      ∀ v r u, Static.Has p false g.ret v → Goal.Promises p g [data] r v →
        Goal.Delivered [] t r (some dst) v u → Full.typed p f u = true →
        ∀ k, k ≤ n+1+N → I (pos i next k spine) (Calls.boot f i u b input) w) :
    localGoal p b Q (timedExtend p I high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  let m := Calls.boot f i s b input
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found,
    Machine.engine] at progress ⊢
  rcases valueAction (m := m) (dst := dst) (op := op) fn (by simp [body]) ordinary params w rs
    with ⟨_,bad,free⟩ | ⟨data,t,read,live,space,run⟩
  · rw [bad]
    exact free
  rw [run] at progress ⊢
  let up := {m.live with store := t}
  let child : Calls.State := ⟨⟨j,Goal.loaded g [data],[],[],some dst⟩,m.input,[up],m.room-1⟩
  have shape : Calls.shape p child = true := progress.1
  have held : Full.typed p g (Goal.loaded g [data]) = true := Goal.actTyped (S := child) shape fn
  have good : Goal.Suits p g [data] := by
    refine ⟨by simp [params],?_,by simpa using live⟩
    rintro (_|k) v d atSlot localDecl
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at atSlot
      subst v
      exact Static.complete (Goal.slotHas held rfl localDecl) live
    · simp at atSlot
  obtain ⟨pre,after⟩ := resume data t read
  obtain ⟨enough,closed,_⟩ := Calls.declaredParts decl
  have plain : ∀ arg ∈ g.params, arg.mode ≠ .RefMut := by simp [params]
  let caller : Raw.Frame Window := ⟨i,.block next :: spine,false,false⟩
  have ctrl : (Raw.step machine p b {} (pos i x n spine)).state =
      ⟨Raw.start machine j code,[caller],n+1⟩ := by
    change 0 < b.depth-1 at space
    have low : ¬ 1 ≥ b.depth := by omega
    rw [Static.fetched' (k := spine) rfl found (time found fresh) rfl,Calls.planCall rfl fn body]
    simp only [pos,Raw.act,List.length_nil,Nat.zero_add,low,if_false]
    rfl
  simp only [localGoal,ctrl]
  refine .inr ⟨n+1+N,N,g,room,Nat.le_refl _,fn,uniform data good pre,
    g,[data],up,caller,[],[],fn,plain,rfl,rfl,rfl,
    leafStart closed enough plain finite body checked generated valid good pre rfl,?_⟩
  intro v r u value post given shaped k early
  have restored : m.room-1+1 = m.room := by omega
  change Calls.shape p ⟨{m.live with store := u},m.input,[],m.room-1+1⟩ = true at shaped
  change I _ ⟨{m.live with store := u},m.input,[],m.room-1+1⟩ w
  rw [restored] at shaped ⊢
  have typed := Goal.actTyped (S := Calls.boot f i u b input) shaped idx
  exact after v r u value post given typed k early

end Makoto.S1.HostLive.StaticFlow.Sequence
