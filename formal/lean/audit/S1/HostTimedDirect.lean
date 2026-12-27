import HostDirectStep
import HostTimedChild

/-! A shared call pays one tick and reserves an allowance for the
    ordinary callee. Only the tick at return needs to meet the deadline. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g : Func} {slots : List Nat}
  {i j dst site n : Nat} {q : Schema.Place} {sp : Schema.Span} {x next : Window}
  {spine : Raw.Spine Window} {s : Store} {b : Raw.Budget} {input : Calls.Oracle}
  {obs : Machine.Obs} {w : Effects.World} {root : Origin}
  {I : Continue Window} {Q : Machine.Goal Window}
  {code : Block} {rows : List Goal.Obligation}

theorem timedDirectStep {N high : Nat} (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains root p b (pos i x n spine) (Calls.boot f i s b input))
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) [.Shared q] [],site,sp⟩,next))
    (fn : p.fns[j]? = some g) (decl : Calls.declared p g = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Ref⟩])
    (slice : Calls.elems p g 0 = true) (finite : g.mayDiverge = false)
    (body : g.body = some code)
    (checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p)
    (uniform : ∀ v, Goal.Suits p g [v] → Goal.Requires p g [v] →
      Bound p g [.block (machine.start code)] (Goal.loaded g [v]) N)
    (room : n+1+N ≤ high)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs)
    (resume : ∀ data, Full.view s q true = some data → Goal.Requires p g [data] ∧
      ∀ v t u, Static.Has p false g.ret v → Goal.Promises p g [data] t v →
        Goal.Delivered [] s t (some dst) v u → Full.typed p f u = true →
        ∀ k, k ≤ n+1+N → I (pos i next k spine) (Calls.boot f i u b input) w) :
    localGoal p b Q (timedExtend p I high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  have base := directStep (Q := Q) (I := due I (n+1+N)) selected idx inv found fn decl
    ordinary params slice finite body checked generated valid fresh rs resume
  let m := Calls.boot f i s b input
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found,
    Machine.engine] at progress base ⊢
  rcases directAction (m := m) (dst := dst) (q := q) fn (by simp [body]) ordinary params slice w rs
    with ⟨_,bad,free⟩ | ⟨data,read,live,space,run⟩
  · rw [bad]
    exact free
  rw [run] at progress base ⊢
  let child : Calls.State := ⟨⟨j,Goal.loaded g [data],[0],[],some dst⟩,m.input,[m.live],m.room-1⟩
  have shape : Calls.shape p child = true := progress.1
  have held : Full.typed p g (Goal.loaded g [data]) = true := Goal.actTyped (S := child) shape fn
  have good : Goal.Suits p g [data] := by
    refine ⟨by simp [params],?_,by simpa using live⟩
    rintro (_|k) v d atSlot localDecl
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at atSlot
      subst v
      exact Static.complete (Goal.slotHas held rfl localDecl) live
    · simp at atSlot
  have bound := uniform data good (resume data read).1
  let caller : Raw.Frame Window := ⟨i,.block next :: spine,false,false⟩
  have ctrl : (Raw.step machine p b {} (pos i x n spine)).state =
      ⟨Raw.start machine j code,[caller],n+1⟩ := by
    change 0 < b.depth-1 at space
    have low : ¬ 1 ≥ b.depth := by omega
    rw [Static.fetched' (k := spine) rfl found (time found fresh) rfl,Calls.planCall rfl fn body]
    simp only [pos,Raw.act,List.length_nil,Nat.zero_add,low,if_false]
    rfl
  simp only [localGoal,ctrl] at base ⊢
  rcases base with resumed | leaf
  · exact .inl (resumed (Nat.le_add_right _ _))
  · exact .inr ⟨n+1+N,N,g,room,Nat.le_refl _,fn,bound,leaf⟩

end Makoto.S1.HostLive.StaticFlow.Sequence
