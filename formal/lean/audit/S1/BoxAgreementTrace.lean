import BoxAgreementCheck

/-! A coupled derivation with a proof of agreement after each
primitive update. Composition shares the same intermediate frames
and words, including on the back edge of each loop round. -/
namespace Makoto.S1.Linear.Agreement
open Bridge OpenBoxes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

inductive Together (bs : Live) (p : Program State Int) :
    Body → Plan → State → State → Flow Int → Prop → Frame → Frame → Prop where
  | skip {s a l r} (owner : applyAction l 0 a = some r) (agree : Agree bs s r) :
      Together bs p .skip (.atom a) s s .next True l r
  | act {s t o a l r} (step : Op.run o s (.ok t)) (owner : applyAction l 0 a = some r) (agree : Agree bs t r) :
      Together bs p (.act o) (.atom a) s t .next True l r
  | check {s a q l r} (owner : applyAction l 0 a = some r) (agree : Agree bs s r) :
      Together bs p (.check q) (.atom a) s s .next (q s) l r
  | ret {s v l} : Together bs p (.ret v) .finish s s (.ret (v s)) True l l
  | give {s v a l r} (owner : applyAction l (v s) a = some r) (agree : Agree bs s r) :
      Together bs p (.ret v) (.seq (.atom a) .finish) s s (.ret (v s)) True l r
  | brk {s d l} : Together bs p (.brk d) (.brk d) s s (.brk d) True l l
  | cont {s d l} : Together bs p (.cont d) (.cont d) s s (.cont d) True l l
  | seq {c d a b s t u x g h l m r} (first : Together bs p c a s t .next g l m)
      (rest : Together bs p d b t u x h m r) : Together bs p (.seq c d) (.seq a b) s u x (g ∧ h) l r
  | stop {c d a b s t x g l r} (first : Together bs p c a s t x g l r) (exit : x ≠ .next) :
      Together bs p (.seq c d) (.seq a b) s t x g l r
  | gate {c a test e s t x g l r} (ok : test s = true) (run : Together bs p c a s t x g l r) :
      Together bs p (.branch test c (.abort e)) a s t x g l r
  | yes {c d a b test s t x g l r} (ok : test s = true) (run : Together bs p c a s t x g l r) :
      Together bs p (.branch test c d) (.either a b) s t x g l r
  | no {c d a b test s t x g l r} (ok : test s = false) (run : Together bs p d b s t x g l r) :
      Together bs p (.branch test c d) (.either a b) s t x g l r
  | again {inv ord c a s t u x y g h l m r} (round : Together bs p c a s t x g l m)
      (again : back x = true) (rest : Together bs p (.loop inv ord c) (.loop a) t u y h m r) :
      Together bs p (.loop inv ord c) (.loop a) s u y (inv s ∧ g ∧ h) l r
  | leave {inv ord c a s t x g l r} (round : Together bs p c a s t x g l r)
      (stop : back x = false) :
      Together bs p (.loop inv ord c) (.loop a) s t (unwind x) (inv s ∧ g) l r
  | call {id enter resume a s t g l r v}
      (child : Run p (p.lookup id).body (enter s) t (.ret v) g)
      (owner : applyAction l v a = some r) (agree : Agree bs (resume s t v) r) :
      Together bs p (.call id enter resume) (.atom a) s (resume s t v) .next g l r

variable {bs : Live} {p : Program State Int} {c : Body} {a : Plan} {s t : State}
    {x : Flow Int} {g : Prop} {l r : Frame}


theorem Together.joint (h : Together bs p c a s t x g l r) : Joint p c a s t x g l r := by
  induction h with
  | skip owner _ => exact .skip owner
  | act step owner _ => exact .act step owner
  | check owner _ => exact .check owner
  | ret => exact .ret
  | give owner _ => exact .give owner
  | brk => exact .brk
  | cont => exact .cont
  | seq _ _ ih jh => exact .seq ih jh
  | stop _ exit ih => exact .stop ih exit
  | gate ok _ ih => exact .gate ok ih
  | yes ok _ ih => exact .yes ok ih
  | no ok _ ih => exact .no ok ih
  | again _ edge _ ih jh => exact .again ih edge jh
  | leave _ stop ih => exact .leave ih stop
  | call child owner _ => exact .call child owner

theorem Together.final (h : Together bs p c a s t x g l r)
    (ok : Agree bs s l) : Agree bs t r := by
  induction h with
  | skip _ eq | act _ _ eq | check _ eq | give _ eq | call _ _ eq => exact eq
  | ret | brk | cont => exact ok
  | seq _ _ ih jh | again _ _ _ ih jh => exact jh (ih ok)
  | stop _ _ ih | gate _ _ ih | yes _ _ ih | no _ _ ih | leave _ _ ih => exact ih ok

#print axioms Together.joint
#print axioms Together.final
end Makoto.S1.Linear.Agreement
