import ConditionTransfers

/-! Relate each actual step to the structural successor census. Follow the
effects and normal event trees along arbitrary covered prefixes, including
the step that leaves the inventory. -/
namespace NiuePay.Prefix
open Trajectory
open Trajectory.Flat (State fetch commit)
open HiddenRegisters (sites)
open RetailDecode (Effect Registers Memory)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def Routed (pc w next link : Nat) : Prop :=
  .direct next ∈ edges pc w ∨ .fall next ∈ edges pc w ∨
    (.register ∈ edges pc w ∧ next = link)

theorem routed {a : Body.Action} {pc w : Nat} {e : Effect} {r : Registers} {m : Memory}
    (act : Body.expected pc w = some a) (issued : Body.issue r m pc a = some e) :
    Routed pc w e.next (r 30) := by
  unfold Body.expected at act
  unfold Routed edges
  split at act
  · rename_i yes
    obtain ⟨p,op,rfl⟩ := Option.map_eq_some_iff.mp act
    rw [if_pos yes,op]
    cases p <;> simp only [Body.issue,SailControl.effect,Option.pure_def] at issued
    all_goals first | cases issued
                    | (obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp issued; cases ret)
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false]
    all_goals first | (split <;> simp) | simp
  · rename_i no
    rw [if_neg no]
    right
    left
    have fall : e.next = (pc+4)%2^64 := by
      cases a with
      | branch p =>
        repeat' split at act
        all_goals first | contradiction
                        | (obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp act; contradiction)
      | mem p =>
        simp only [Body.issue,SailMemory.issue] at issued
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp issued
        obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp rest
        split at result <;>
          obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp result <;> cases ret <;>
          exact SailControl.trunc _ _
      | add p => cases issued; exact SailControl.trunc _ _
      | simd p => cases issued; rfl
      | scalar p =>
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp issued
        exact SailControl.trunc _ _
    rw [fall]
    exact List.mem_cons_self

theorem leaving {pc w next link : Nat} (site : (pc,w) ∈ sites)
    (step : Routed pc w next link) (out : next ∉ sites.map Prod.fst) :
    next ∈ destinations ∨ (.register ∈ edges pc w ∧ next = link) := by
  have extend {e : Edge} (h : e ∈ edges pc w) : e ∈ allEdges :=
    List.mem_flatMap.mpr ⟨(pc,w),site,h⟩
  have listed {b : Bool} (h : (b,next) ∈ exits) : next ∈ destinations :=
    List.contains_iff_mem.mp (List.all_eq_true.mp census.2.2.2.2.2.2.2.1 _ h)
  rw [← SailPath.location] at out
  rcases step with direct | fall | ret
  · left
    apply listed (b := true)
    exact List.mem_filterMap.mpr ⟨_,extend direct,by simp only [if_neg out]⟩
  · left
    apply listed (b := false)
    exact List.mem_filterMap.mpr ⟨_,extend fall,by simp only [if_neg out]⟩
  · exact Or.inr ret

/-- Each effect has a live decode, one nonempty normal helper trace
on each side for any common inputs, and an actual successor edge. -/
def Retired (s : State) (e : Effect) : Prop :=
  ∃ w req a tree,
    fetch s.bytes s.pc = some w ∧ (s.pc,w) ∈ sites ∧
    (∀ o, Body.request o w = some req ∧ Condition.effect o s = some e) ∧
    Body.action s.pc req = some a ∧ Effects.lookup req = some tree ∧
    (∀ env choices, tree.observe true env choices = tree.observe false env choices ∧
      tree.observe false env choices ≠ [] ∧
      ∀ c, Transfers.count (tree.observe c env choices) = Transfers.measured e) ∧
    (∀ p, a = .branch p → ∀ o, BranchCalls.invoke o (inflate s.regs) s.pc p tree = some e) ∧
    Routed s.pc w e.next (inflate s.regs 30)

theorem retire {s : State} {e : Effect} {w : Nat}
    (read : fetch s.bytes s.pc = some w) (site : (s.pc,w) ∈ sites)
    (edge : independent s = some e) : Retired s e := by
  obtain ⟨req,a,asked,act,expected⟩ := Body.agreement site
  obtain ⟨tree,found,equal⟩ := Effects.reached site (asked .sail)
  have effect (o : Dispatch.Origin) : Condition.effect o s = some e :=
    (localEq o s w read site).trans edge
  have fired (o : Dispatch.Origin) :
      Condition.issue o (inflate s.regs) s.bytes s.pc a = some e := by
    have step := effect o
    simp only [Condition.effect,read,asked,act,bind,Option.bind_some] at step
    exact step
  refine ⟨w,req,a,tree,read,site,fun o => ⟨asked o,effect o⟩,act,found,?_,?_,?_⟩
  · intro env choices
    obtain ⟨h,ne⟩ := equal env choices
    exact ⟨h,ne,fun c => Transfers.faithful act found (fired .sail) c env choices⟩
  · intro p eq o
    subst a
    rw [BranchCalls.connects o _ s.bytes _ _ _ _ act found]
    exact fired o
  · have ok := fired .sail
    rw [Condition.issued,Body.verifiedEq] at ok
    exact routed expected ok

inductive Walk : State → List Effect → State → Prop where
  | done (s) : Walk s [] s
  | step {s e rest t} : Retired s e → Walk (commit s e) rest t → Walk s (e::rest) t

theorem walk (n : Nat) (s : State) :
    let r := run independent n s
    Walk s r.trace r.state := by
  induction n generalizing s with
  | zero => exact .done _
  | succ n ih =>
    rw [run]
    split
    · exact .done _
    · rename_i w read
      split
      · rename_i site
        split
        · exact .done _
        · exact .step (retire read site (by assumption)) (ih _)
      · exact .done _

/-- When a nonempty walk ends outside the address inventory the last
effect is a surveyed direct/fallthrough exit or an actual return.
A changed word at an internal PC is a separate coverage failure. -/
theorem last {s t : State} {es : List Effect} (ran : Walk s es t)
    (nonempty : es ≠ []) (out : t.pc ∉ sites.map Prod.fst) :
    t.pc ∈ destinations ∨
      ∃ prev w initial e, es = initial ++ [e] ∧ Walk s initial prev ∧
        Retired prev e ∧ t = commit prev e ∧ fetch prev.bytes prev.pc = some w ∧
        (prev.pc,w) ∈ sites ∧ .register ∈ edges prev.pc w ∧ t.pc = inflate prev.regs 30 := by
  induction ran with
  | done => contradiction
  | @step s e rest t ok ran ih =>
    by_cases empty : rest = []
    · subst rest
      cases ran
      have edge := ok
      obtain ⟨w,_,_,_,read,site,_,_,_,_,_,h⟩ := edge
      obtain direct|⟨ret,linked⟩ := leaving site h out
      · exact Or.inl direct
      · exact Or.inr ⟨s,w,[],e,rfl,.done s,ok,rfl,read,site,ret,linked⟩
    · obtain direct|⟨prev,w,initial,final,eq,leading,more⟩ := ih empty out
      · exact Or.inl direct
      · subst rest
        exact Or.inr ⟨prev,w,e::initial,final,rfl,.step ok leading,more⟩

theorem covered (n : Nat) (s : State) :
    ∃ t, run independent n s = t ∧ Walk s t.trace t.state ∧ ∀ o,
      run (Condition.effect o) n s = t ∧ Boundary (Condition.effect o) n t ∧
      Condition.advance o t.trace.length s = some t.state := by
  obtain ⟨t,eq,rest⟩ := arbitrary n s
  subst t
  exact ⟨_,rfl,walk n s,rest⟩

#print axioms routed
#print axioms leaving
#print axioms retire
#print axioms walk
#print axioms last
#print axioms covered
end NiuePay.Prefix
