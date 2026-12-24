import BoxAgreementTrace

/-! Construct an agreeing derivation for each completed payload run.
The protection precondition is threaded through the inserted guards. -/
namespace Makoto.S1.Linear.Agreement
open Bridge OpenBoxes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {p : Program State Int} {c : Body} {a : Plan} {s t : State}
    {x : Flow Int} {g : Prop} {l : Frame} {k : Stack} {xs : Live} {r : Option Live}

theorem synchronize {bs : Live} {q : State → Prop} (run : Run p c s t x g) (normal : Complete x)
    (shape : Protect bs q c a) (guarded : q s) (ok : check a k xs = some r) (live : Owns xs l) (start : Agree bs s l) :
    ∃ m, Together bs p c a s t x g l m := by
  induction run generalizing a q k xs r l with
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
      obtain ⟨_,left⟩ := ih trivial front trivial first live start
      obtain ⟨_,eq,state⟩ := walk_safe left.joint.owners first live
      cases eq
      obtain ⟨_,right⟩ := jh normal tail trivial next state (left.final start)
      exact ⟨_,.seq left right⟩
  | stop _ exit ih =>
    cases shape with
    | seq front tail =>
      obtain ⟨_,first,_⟩ := advance ok
      obtain ⟨_,left⟩ := ih normal front trivial first live start
      exact ⟨_,.stop left exit⟩
  | yes h _ ih =>
    cases shape with
    | gate only =>
      obtain ⟨_,j⟩ := ih normal only h ok live start
      exact ⟨_,.gate h j⟩
    | either left _ =>
      rw [check] at ok
      obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,j⟩ := ih normal left trivial first live start
      exact ⟨_,.yes h j⟩
  | no h arm ih =>
    cases shape with
    | gate only => cases arm <;> exact False.elim normal
    | either _ right =>
      rw [check] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,next,_⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,j⟩ := ih normal right trivial next live start
      exact ⟨_,.no h j⟩
  | @repeatRound _ _ _ _ x _ _ _ _ _ _ again _ ih jh =>
    cases shape with
    | loop body =>
      obtain ⟨_,step,stable⟩ := OpenBoxes.resume ok
      have full : Complete x := by cases x <;> first | trivial | contradiction
      obtain ⟨_,left⟩ := ih full body trivial step live start
      obtain ⟨_,right⟩ := jh normal (q := fun _ => True) (.loop body) trivial ok (nextRound left.joint again step stable live) (left.final start)
      exact ⟨_,.again left again right⟩
  | @leave _ _ _ x _ _ _ _ stop ih =>
    cases shape with
    | loop body =>
      obtain ⟨_,step,_⟩ := OpenBoxes.resume ok
      have full : Complete x := by cases x <;> first | trivial | exact normal
      obtain ⟨_,round⟩ := ih full body trivial step live start
      exact ⟨_,.leave round stop⟩
  | @call _ _ _ _ _ _ v child _ =>
    cases shape
    rename_i protectedStep
    obtain ⟨_,step⟩ := consumeStep ok live v
    exact ⟨_,.call child step (protectedStep _ _ _ _ _ guarded step start)⟩
  | @propagate _ _ x _ _ _ _ _ _ _ =>
    cases x <;> exact False.elim normal

#print axioms synchronize
end Makoto.S1.Linear.Agreement
