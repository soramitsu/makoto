import OpenBoxesJoint

/-! Construct the coupled observation for each completed payload run,
starting with exactly the owners required by the checked plan. -/
namespace Makoto.S1.Linear.OpenBoxes
open Bridge
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000


def Complete : Flow Int → Prop
  | .cut | .fault _ => False
  | _ => True

variable {p : Program State Int} {c : Body} {a b : Plan} {s t : State}
    {x : Flow Int} {g : Prop} {l m : Frame} {k : Stack} {xs : Live} {r : Option Live}

theorem consumeStep {u : Action} (ok : check (.atom u) k xs = some r)
    (live : Owns xs l) (v : Int) : ∃ t, applyAction l v u = some t := by
  obtain ⟨ys,step,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨t,done,_⟩ := transfer_exec step live v
  exact ⟨t,done⟩

theorem advance (ok : check (.seq a b) k xs = some r) :
    ∃ ys, check a k xs = some (some ys) ∧ check b k ys = some r := by
  rw [check] at ok
  obtain ⟨_|ys,first,ok⟩ := Option.bind_eq_some_iff.mp ok
  · contradiction
  exact ⟨ys,first,ok⟩

theorem resume (ok : check (.loop a) k xs = some r) :
    ∃ out, check a (xs :: k) xs = some out ∧ out.all (same xs) = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨out,step,_,h,_⟩ := ok
  exact ⟨out,step,by simpa [guard] using h⟩

theorem nextRound (done : Joint p c a s t x g l m) (again : back x = true)
    (ok : check a (xs :: k) xs = some r) (stable : r.all (same xs) = true)
    (live : Owns xs l) : Owns xs m := by
  have h := walk_safe done.owners ok live
  cases x with
  | next =>
    obtain ⟨ys,rfl,state⟩ := h
    exact state.same_slots (by simpa [same,Bool.and_comm] using stable)
  | cont d =>
    cases d with
    | zero =>
      obtain ⟨ys,eq,state⟩ := h
      cases eq
      exact state
    | succ => contradiction
  | _ => contradiction

theorem couple (run : Run p c s t x g) (normal : Complete x)
    (shape : Shape c a) (ok : check a k xs = some r) (live : Owns xs l) :
    ∃ m, Joint p c a s t x g l m := by
  induction run generalizing a k xs r l with
  | cut | error | abort => exact False.elim normal
  | skip =>
    cases shape
    obtain ⟨_,step⟩ := consumeStep ok live 0
    exact ⟨_,.skip step⟩
  | act step =>
    cases shape
    obtain ⟨_,owner⟩ := consumeStep ok live 0
    exact ⟨_,.act step owner⟩
  | check =>
    cases shape
    obtain ⟨_,step⟩ := consumeStep ok live 0
    exact ⟨_,.check step⟩
  | @ret s v =>
    cases shape with
    | ret => exact ⟨_,.ret⟩
    | give =>
      obtain ⟨_,first,_⟩ := advance ok
      obtain ⟨_,step⟩ := consumeStep first live (v s)
      exact ⟨_,.give step⟩
  | brk => cases shape; exact ⟨_,.brk⟩
  | cont => cases shape; exact ⟨_,.cont⟩
  | seq _ _ ih jh =>
    cases shape with
    | seq front tail =>
      obtain ⟨_,first,next⟩ := advance ok
      obtain ⟨_,left⟩ := ih trivial front first live
      obtain ⟨_,eq,state⟩ := walk_safe left.owners first live
      cases eq
      obtain ⟨_,right⟩ := jh normal tail next state
      exact ⟨_,.seq left right⟩
  | stop _ exit ih =>
    cases shape with
    | seq front tail =>
      obtain ⟨_,first,_⟩ := advance ok
      obtain ⟨_,left⟩ := ih normal front first live
      exact ⟨_,.stop left exit⟩
  | yes h _ ih =>
    cases shape with
    | gate only =>
      obtain ⟨_,j⟩ := ih normal only ok live
      exact ⟨_,.gate h j⟩
    | either left _ =>
      rw [check] at ok
      obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,j⟩ := ih normal left first live
      exact ⟨_,.yes h j⟩
  | no h arm ih =>
    cases shape with
    | gate only => cases arm <;> exact False.elim normal
    | either _ right =>
      rw [check] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,next,_⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,j⟩ := ih normal right next live
      exact ⟨_,.no h j⟩
  | @repeatRound _ _ _ _ x _ _ _ _ _ _ again _ ih jh =>
    cases shape with
    | loop body =>
      obtain ⟨_,step,stable⟩ := resume ok
      have full : Complete x := by cases x <;> first | trivial | contradiction
      obtain ⟨_,left⟩ := ih full body step live
      obtain ⟨_,right⟩ := jh normal (.loop body) ok (nextRound left again step stable live)
      exact ⟨_,.again left again right⟩
  | @leave _ _ _ x _ _ _ _ stop ih =>
    cases shape with
    | loop body =>
      obtain ⟨_,step,_⟩ := resume ok
      have full : Complete x := by cases x <;> first | trivial | exact normal
      obtain ⟨_,round⟩ := ih full body step live
      exact ⟨_,.leave round stop⟩
  | @call _ _ _ _ _ _ v child _ =>
    cases shape
    obtain ⟨_,step⟩ := consumeStep ok live v
    exact ⟨_,.call child step⟩
  | @propagate _ _ x _ _ _ _ _ _ _ =>
    cases x <;> exact False.elim normal

#print axioms consumeStep
#print axioms advance
#print axioms resume
#print axioms nextRound
#print axioms couple
end Makoto.S1.Linear.OpenBoxes
