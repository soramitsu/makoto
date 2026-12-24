import OpenBoxesShape

/-! A shared derivation. The two components traverse the same arms
and loop rounds. In a call the payload supplied to the owner action
is the return of that very child execution. -/
namespace Makoto.S1.Linear.OpenBoxes
open Bridge
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def forget : Flow Int → Flow Unit
  | .ret _ => .ret ()
  | .brk d => .brk d
  | .cont d => .cont d
  | .fault e => .fault e
  | .next => .next
  | .cut => .cut

theorem forward (x : Flow Int) : back (forget x) = back x := by
  cases x <;> first | rfl | cases ‹Nat› <;> rfl

theorem outside (x : Flow Int) : forget (unwind x) = unwind (forget x) := by
  cases x with
  | brk d | cont d => cases d <;> rfl
  | _ => rfl

inductive Joint (p : Program State Int) :
    Body → Plan → State → State → Flow Int → Prop → Frame → Frame → Prop where
  | skip {s a l r} (owner : applyAction l 0 a = some r) :
      Joint p .skip (.atom a) s s .next True l r
  | act {s t o a l r} (step : Op.run o s (.ok t)) (owner : applyAction l 0 a = some r) :
      Joint p (.act o) (.atom a) s t .next True l r
  | check {s a q l r} (owner : applyAction l 0 a = some r) :
      Joint p (.check q) (.atom a) s s .next (q s) l r
  | ret {s v l} : Joint p (.ret v) .finish s s (.ret (v s)) True l l
  | give {s v a l r} (owner : applyAction l (v s) a = some r) :
      Joint p (.ret v) (.seq (.atom a) .finish) s s (.ret (v s)) True l r
  | brk {s d l} : Joint p (.brk d) (.brk d) s s (.brk d) True l l
  | cont {s d l} : Joint p (.cont d) (.cont d) s s (.cont d) True l l
  | seq {c d a b s t u x g h l m r} (first : Joint p c a s t .next g l m)
      (rest : Joint p d b t u x h m r) : Joint p (.seq c d) (.seq a b) s u x (g ∧ h) l r
  | stop {c d a b s t x g l r} (first : Joint p c a s t x g l r) (exit : x ≠ .next) :
      Joint p (.seq c d) (.seq a b) s t x g l r
  | gate {c a test e s t x g l r} (ok : test s = true) (run : Joint p c a s t x g l r) :
      Joint p (.branch test c (.abort e)) a s t x g l r
  | yes {c d a b test s t x g l r} (ok : test s = true) (run : Joint p c a s t x g l r) :
      Joint p (.branch test c d) (.either a b) s t x g l r
  | no {c d a b test s t x g l r} (ok : test s = false) (run : Joint p d b s t x g l r) :
      Joint p (.branch test c d) (.either a b) s t x g l r
  | again {inv ord c a s t u x y g h l m r} (round : Joint p c a s t x g l m)
      (again : back x = true) (rest : Joint p (.loop inv ord c) (.loop a) t u y h m r) :
      Joint p (.loop inv ord c) (.loop a) s u y (inv s ∧ g ∧ h) l r
  | leave {inv ord c a s t x g l r} (round : Joint p c a s t x g l r)
      (stop : back x = false) :
      Joint p (.loop inv ord c) (.loop a) s t (unwind x) (inv s ∧ g) l r
  | call {id enter resume a s t g l r v}
      (child : Run p (p.lookup id).body (enter s) t (.ret v) g)
      (owner : applyAction l v a = some r) :
      Joint p (.call id enter resume) (.atom a) s (resume s t v) .next g l r

variable {p : Program State Int} {c : Body} {a : Plan} {s t : State}
    {x : Flow Int} {g : Prop} {l r : Frame}

theorem Joint.payload (j : Joint p c a s t x g l r) : Run p c s t x g := by
  induction j with
  | skip => exact .skip
  | act step => exact .act step
  | check => exact .check
  | ret | give => exact .ret
  | brk => exact .brk
  | cont => exact .cont
  | seq _ _ a b => exact .seq a b
  | stop _ h a => exact .stop a h
  | gate h _ a | yes h _ a => exact .yes h a
  | no h _ a => exact .no h a
  | again _ h _ a b => exact .repeatRound a h b
  | leave _ h a => exact .leave a h
  | call child => exact .call child

theorem Joint.owners (j : Joint p c a s t x g l r) : Walk a l r (forget x) := by
  induction j with
  | skip ok | act _ ok | check ok | call _ ok => exact .act ok
  | ret => exact .done
  | give ok => exact .seq (.act ok) .done
  | brk => exact .brk
  | cont => exact .cont
  | seq _ _ a b => exact .seq a b
  | stop _ h a => exact .stop a (by cases ‹Flow Int› <;> first | contradiction | simp [forget])
  | gate _ _ a => exact a
  | yes _ _ a => exact .yes a
  | no _ _ a => exact .no a
  | again _ h _ a b => exact .again a (by rw [forward,h]) b
  | leave _ h a => rw [outside]; exact .leave a (by rw [forward,h])

#print axioms Joint.payload
#print axioms Joint.owners
end Makoto.S1.Linear.OpenBoxes
