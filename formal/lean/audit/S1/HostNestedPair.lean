import HostNestedLent
import HostTimedValues

/-! A by-value helper call at any stack depth, including from a caller
    holding shared and exclusive loans. Read operands in order and
    restore the same views and loan targets with the delivered store. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g entry : Func} {slots : List Nat}
  {i j dst site n : Nat} {sp : Schema.Span} {x next : Window}
  {saved : List (Raw.Frame Window)} {outer : List Calls.Act} {home : Option Nat} {depth : Nat}
  {views : List Nat} {back : Calls.Targets}
  {spine : Raw.Spine Window} {s : Store} {b : Raw.Budget} {input : Calls.Oracle}
  {obs : Machine.Obs} {w : Effects.World} {root : Origin}
  {I : Continue Window} {Q : Machine.Goal Window}
  {code : Block} {rows : List Goal.Obligation}

theorem timedValuesStep {N high : Nat} {xs : List Arg} {os : List Schema.Operand}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains root p b (pos saved i x n spine) (lent outer home depth input i s views back))
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) xs [],site,sp⟩,next))
    (fn : p.fns[j]? = some g) (decl : Calls.declared p g = true)
    (ordinary : g.intrinsic = none) (params : ∀ q ∈ g.params, q.mode = .Value)
    (operands : Calls.operandsOf xs = some os) (len : g.params.length = os.length)
    (finite : g.mayDiverge = false)
    (body : g.body = some code)
    (checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p)
    (uniform : ∀ vs, Goal.Suits p g vs → Goal.Requires p g vs →
      Bound p g [.block (machine.start code)] (Goal.loaded g vs) N)
    (room : n+1+N ≤ high)
    (fresh : spent machine b (pos saved i x n spine) = false) (rs : Machine.Tape obs)
    (resume : ∀ data t, Full.readAll s os = some (data,t) → Goal.Requires p g data ∧
      ∀ v r u, Static.Has p false g.ret v → Goal.Promises p g data r v →
        Goal.Delivered [] t r (some dst) v u → Full.typed p f u = true →
        ∀ k, k ≤ n+1+N → I (pos saved i next k spine) (lent outer home depth input i u views back) w) :
    localGoal p b Q (timedExtend p I high) (pos saved i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨lent outer home depth input i s views back,w,rs⟩
        (pos saved i x n spine).live.stack) := by
  let m := lent outer home depth input i s views back
  have progress := advance (f := entry) (closedCalls selected) inv fresh w rs
  simp only [show (pos saved i x n spine).live.stack = .block x :: spine from rfl,effectAt,found,
    Machine.engine] at progress ⊢
  rcases valuesAction (m := m) (dst := dst) fn (by simp [body]) ordinary params operands len w rs
    with ⟨_,bad,free⟩ | ⟨data,t,read,space,run⟩
  · rw [bad]
    exact free
  rw [run] at progress ⊢
  let up := {m.live with store := t}
  let child : Calls.State := ⟨⟨j,Goal.loaded g data,[],[],some dst⟩,m.input,up::outer,m.room-1⟩
  have shape : Calls.shape p child = true := progress.1
  have held : Full.typed p g (Goal.loaded g data) = true := Goal.actTyped (S := child) shape fn
  have good : Goal.Suits p g data := by
    obtain ⟨count,live⟩ := Goal.allLive read
    refine ⟨count.trans len.symm,?_,live⟩
    intro k v d atSlot localDecl
    apply Static.complete (Goal.slotHas held _ localDecl) (live _ (List.mem_of_getElem? atSlot))
    change (data ++ _)[k]? = some v
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atSlot).choose]
    exact atSlot
  obtain ⟨pre,after⟩ := resume data t read
  obtain ⟨enough,closed,_⟩ := Calls.declaredParts decl
  have plain : ∀ arg ∈ g.params, arg.mode ≠ .RefMut := fun q h => by simp [params q h]
  let caller : Raw.Frame Window := ⟨i,.block next :: spine,false,false⟩
  have ctrl : (Raw.step machine p b {} (pos saved i x n spine)).state =
      ⟨Raw.start machine j code,caller::saved,n+1⟩ := by
    obtain ⟨_,live⟩ := inv
    obtain ⟨stackLen,depthEq,_⟩ := live.synced
    change saved.length = outer.length at stackLen
    change depth + outer.length + 1 = b.depth at depthEq
    change 0 < depth at space
    have low : ¬ saved.length + 1 ≥ b.depth := by omega
    rw [Static.fetched' (k := spine) rfl found (time found fresh) rfl,Calls.planCall rfl fn body]
    simp only [pos,Raw.act,low,if_false]
    rfl
  simp only [localGoal,ctrl]
  refine .inr ⟨n+1+N,N,g,room,Nat.le_refl _,fn,uniform data good pre,
    g,data,up,caller,saved,outer,fn,plain,rfl,rfl,rfl,
    leafStart closed enough plain finite body checked generated valid good pre rfl,?_⟩
  intro v r u value post given shaped k early
  have restored : m.room-1+1 = m.room := by omega
  change Calls.shape p ⟨{m.live with store := u},m.input,outer,m.room-1+1⟩ = true at shaped
  change I _ ⟨{m.live with store := u},m.input,outer,m.room-1+1⟩ w
  rw [restored] at shaped ⊢
  have typed := Goal.actTyped (S := lent outer home depth input i u views back) shaped idx
  exact after v r u value post given typed k early

theorem timedPairStep {N high : Nat} {a z : Schema.Operand}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains root p b (pos saved i x n spine) (lent outer home depth input i s views back))
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) [.Value a,.Value z] [],site,sp⟩,next))
    (fn : p.fns[j]? = some g) (decl : Calls.declared p g = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩])
    (finite : g.mayDiverge = false)
    (body : g.body = some code)
    (checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p)
    (uniform : ∀ v₁ v₂, Goal.Suits p g [v₁,v₂] → Goal.Requires p g [v₁,v₂] →
      Bound p g [.block (machine.start code)] (Goal.loaded g [v₁,v₂]) N)
    (room : n+1+N ≤ high)
    (fresh : spent machine b (pos saved i x n spine) = false) (rs : Machine.Tape obs)
    (resume : ∀ v₁ t v₂ t', Full.readOperand s a = some (v₁,t) →
      Full.readOperand t z = some (v₂,t') → Goal.Requires p g [v₁,v₂] ∧
      ∀ v r u, Static.Has p false g.ret v → Goal.Promises p g [v₁,v₂] r v →
        Goal.Delivered [] t' r (some dst) v u → Full.typed p f u = true →
        ∀ k, k ≤ n+1+N → I (pos saved i next k spine) (lent outer home depth input i u views back) w) :
    localGoal p b Q (timedExtend p I high) (pos saved i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨lent outer home depth input i s views back,w,rs⟩
        (pos saved i x n spine).live.stack) := by
  have allowance : ∀ vs, Goal.Suits p g vs → Goal.Requires p g vs →
      Bound p g [.block (machine.start code)] (Goal.loaded g vs) N := by
    intro vs good pre
    have count := good.count
    rw [params] at count
    rcases vs with _|⟨u,_|⟨v,_|⟨w,rest⟩⟩⟩ <;> simp at count
    exact uniform _ _ good pre
  refine timedValuesStep (os := [a,z]) selected idx inv found fn decl ordinary
    (by simp [params]) rfl (by simp [params]) finite body checked generated valid allowance
    room fresh rs ?_
  intro vs u read
  cases left : Full.readOperand s a with
  | none => simp [Full.readAll,left] at read
  | some pair =>
    obtain ⟨v₁,t⟩ := pair
    cases right : Full.readOperand t z with
    | none => simp [Full.readAll,left,right] at read
    | some pair =>
      obtain ⟨v₂,t'⟩ := pair
      simp [Full.readAll,left,right] at read
      obtain ⟨rfl,rfl⟩ := read
      exact resume _ _ _ _ left right

#print axioms timedValuesStep
#print axioms timedPairStep
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
