import CombinedTrace

/-! Induct on the payload derivation itself, including its call child.
    Every restart uses the maintained loop predicate. No fuel bound on
    the dynamic call stack appears in this proof. -/
namespace Makoto.S1.Linear.Combined
open Bridge OpenBoxes
open Agreement (Agree mask inert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def Global (ds : Linear.Table) :=
  ∀ id child s, ds[id]? = some (.routine child) → pre child.fn.base s →
    check child.plan [] child.start = some none ∧
    Owns child.start (project child.start s) ∧ Agree (mask child) s (project child.start s) ∧
    Protect ds (mask child) (fun t => t = s) ((program ds).lookup id).body child.plan

theorem globalProtection {p : Schema.Program} {ds : Linear.Table} {inv : Inventory}
    (accepted : Accepted p ds) (matched : Mutable.Matches (ds.map erase) inv)
    (valid : Valid inv.goals) : Global ds := by
  intro id r s hit domain
  have ok : balanced (.routine r) = true :=
    List.all_eq_true.mp accepted.owners _ (List.mem_of_getElem? hit)
  have checked : validate ds (mask r) r.fn.body r.plan = true :=
    List.all_eq_true.mp accepted.mixed _ (List.mem_of_getElem? hit)
  have adm : Mutable.OpenLoans.Admitted (ds.map erase) id s := by
    change ((program ds).lookup id).pre s
    rw [OpenBoxes.lookup hit]
    exact domain
  refine ⟨eq_of_beq ok,(OpenBoxes.admitted accepted.paired hit domain).2.2,
    Agreement.initial_ok _ (fun _ m => List.mem_append_left _ m) _,?_⟩
  rw [OpenBoxes.lookup hit]
  exact protectedBody hit domain
    (fun _ _ path => (transfer accepted matched valid adm .start (pos hit) path).2)
    (by rintro _ rfl _ _ edge; exact edge) checked

variable {ds : Linear.Table} {c : Body} {a : Plan} {s t : State}
    {x : Flow Int} {g : Prop} {l : Frame} {k : Stack} {xs : Live} {r : Option Live}

theorem synchronize (all : Global ds) {bs : Live} {q : State → Prop} (run : Run (program ds) c s t x g) (normal : Complete x)
    (shape : Protect ds bs q c a) (guarded : q s) (ok : check a k xs = some r) (live : Owns xs l) (start : Agree bs s l) :
    ∃ m, Trace ds bs c a s t x g l m := by
  induction run generalizing a q bs k xs r l with
  | cut | error | abort => exact False.elim normal
  | skip =>
    cases shape
    rename_i protectedStep
    obtain ⟨_,step⟩ := consumeStep ok live 0
    exact ⟨_,.skip step (inert start protectedStep step)⟩
  | act step =>
    cases shape
    rename_i protectedStep
    obtain ⟨_,owner⟩ := consumeStep ok live 0
    exact ⟨_,.act step owner (protectedStep _ _ _ _ step owner start)⟩
  | check =>
    cases shape
    rename_i protectedStep
    obtain ⟨_,step⟩ := consumeStep ok live 0
    exact ⟨_,.check step (inert start protectedStep step)⟩
  | @ret s v =>
    cases shape with
    | ret => exact ⟨_,.ret⟩
    | give law =>
      obtain ⟨_,first,_⟩ := advance ok
      obtain ⟨_,step⟩ := consumeStep first live (v s)
      exact ⟨_,.give step (inert start law step)⟩
  | brk => cases shape; exact ⟨_,.brk⟩
  | cont => cases shape; exact ⟨_,.cont⟩
  | seq _ _ ih jh =>
    cases shape with
    | seq front tail =>
      obtain ⟨_,first,next⟩ := advance ok
      obtain ⟨_,left⟩ := ih trivial front guarded first live start
      obtain ⟨_,eq,state⟩ := walk_safe left.joint.owners first live
      cases eq
      obtain ⟨_,right⟩ := jh normal tail ⟨_,_,guarded,left.joint.payload⟩ next state (left.final start)
      exact ⟨_,.seq left right⟩
  | stop _ exit ih =>
    cases shape with
    | seq front tail =>
      obtain ⟨_,first,_⟩ := advance ok
      obtain ⟨_,left⟩ := ih normal front guarded first live start
      exact ⟨_,.stop left exit⟩
  | yes h _ ih =>
    cases shape with
    | gate only =>
      obtain ⟨_,j⟩ := ih normal only ⟨guarded,h⟩ ok live start
      exact ⟨_,.gate h j⟩
    | either left _ =>
      rw [check] at ok
      obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,j⟩ := ih normal left ⟨guarded,h⟩ first live start
      exact ⟨_,.yes h j⟩
  | no h arm ih =>
    cases shape with
    | gate only => cases arm <;> exact False.elim normal
    | either _ right =>
      rw [check] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,next,_⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,j⟩ := ih normal right ⟨guarded,h⟩ next live start
      exact ⟨_,.no h j⟩
  | @repeatRound _ _ _ _ x _ _ _ _ _ _ again _ ih jh =>
    cases shape with
    | loop enter preserve body =>
      obtain ⟨_,step,stable⟩ := OpenBoxes.resume ok
      have full : Complete x := by cases x <;> first | trivial | contradiction
      obtain ⟨_,left⟩ := ih full body (enter _ guarded) step live start
      obtain ⟨_,right⟩ := jh normal (.loop (fun _ h => h) preserve body)
        (preserve _ _ _ _ (enter _ guarded) left.joint.payload again) ok (nextRound left.joint again step stable live) (left.final start)
      exact ⟨_,.again left again right⟩
  | @leave _ _ _ x _ _ _ _ stop ih =>
    cases shape with
    | loop enter preserve body =>
      obtain ⟨_,step,_⟩ := OpenBoxes.resume ok
      have full : Complete x := by cases x <;> first | trivial | exact normal
      obtain ⟨_,round⟩ := ih full body (enter _ guarded) step live start
      exact ⟨_,.leave round stop⟩

  | @call _ _ _ _ _ _ v child ih =>
    cases shape
    rename_i obligation
    obtain ⟨_,step⟩ := consumeStep ok live v
    obtain ⟨_,edge⟩ := obligation _ _ _ _ _ _ guarded child step start
    obtain ⟨plan,owned,agree,shape⟩ := all _ _ _ edge.target edge.admitted
    obtain ⟨_,trace⟩ := ih trivial shape rfl plan owned agree
    have clear := ((Linear.drained plan owned trace.joint.owners).resolve_left (by intro h; cases h)).2
    exact ⟨_,.call edge trace clear step⟩
  | @propagate _ _ x _ _ _ _ _ _ _ =>
    cases x <;> exact False.elim normal

#print axioms globalProtection
#print axioms synchronize
end Makoto.S1.Linear.Combined
