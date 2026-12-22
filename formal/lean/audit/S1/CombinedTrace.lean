import CombinedProtect

/-! A joint trace across all dynamic call depths. Each child uses the
    same input, output, return value and assertion proof as the word
    execution. Its final owner frame is empty before caller resumption. -/
namespace Makoto.S1.Linear.Combined
open Bridge OpenBoxes
open Agreement (Agree mask Together)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

inductive Trace (ds : Linear.Table) : Live →
    Body → Plan → State → State → Flow Int → Prop → Frame → Frame → Prop where
  | skip {bs s a l r} (owner : applyAction l 0 a = some r) (agree : Agree bs s r) :
      Trace ds bs .skip (.atom a) s s .next True l r
  | act {bs s t o a l r} (step : Op.run o s (.ok t)) (owner : applyAction l 0 a = some r) (agree : Agree bs t r) :
      Trace ds bs (.act o) (.atom a) s t .next True l r
  | check {bs s a q l r} (owner : applyAction l 0 a = some r) (agree : Agree bs s r) :
      Trace ds bs (.check q) (.atom a) s s .next (q s) l r
  | ret {bs s v l} : Trace ds bs (.ret v) .finish s s (.ret (v s)) True l l
  | give {bs s v a l r} (owner : applyAction l (v s) a = some r) (agree : Agree bs s r) :
      Trace ds bs (.ret v) (.seq (.atom a) .finish) s s (.ret (v s)) True l r
  | brk {bs s d l} : Trace ds bs (.brk d) (.brk d) s s (.brk d) True l l
  | cont {bs s d l} : Trace ds bs (.cont d) (.cont d) s s (.cont d) True l l
  | seq {bs c d a b s t u x g h l m r} (first : Trace ds bs c a s t .next g l m)
      (rest : Trace ds bs d b t u x h m r) : Trace ds bs (.seq c d) (.seq a b) s u x (g ∧ h) l r
  | stop {bs c d a b s t x g l r} (first : Trace ds bs c a s t x g l r) (exit : x ≠ .next) :
      Trace ds bs (.seq c d) (.seq a b) s t x g l r
  | gate {bs c a test e s t x g l r} (ok : test s = true) (run : Trace ds bs c a s t x g l r) :
      Trace ds bs (.branch test c (.abort e)) a s t x g l r
  | yes {bs c d a b test s t x g l r} (ok : test s = true) (run : Trace ds bs c a s t x g l r) :
      Trace ds bs (.branch test c d) (.either a b) s t x g l r
  | no {bs c d a b test s t x g l r} (ok : test s = false) (run : Trace ds bs d b s t x g l r) :
      Trace ds bs (.branch test c d) (.either a b) s t x g l r
  | again {bs inv ord c a s t u x y g h l m r} (round : Trace ds bs c a s t x g l m)
      (again : back x = true) (rest : Trace ds bs (.loop inv ord c) (.loop a) t u y h m r) :
      Trace ds bs (.loop inv ord c) (.loop a) s u y (inv s ∧ g ∧ h) l r
  | leave {bs inv ord c a s t x g l r} (round : Trace ds bs c a s t x g l r)
      (stop : back x = false) :
      Trace ds bs (.loop inv ord c) (.loop a) s t (unwind x) (inv s ∧ g) l r

  | call {bs id enter resume a s t g l r v child drained}
      (edge : Boundary ds bs id enter resume a s t v l r child)
      (nested : Trace ds (mask child) ((program ds).lookup id).body child.plan
        (enter s) t (.ret v) g (project child.start (enter s)) drained)
      (clear : ∀ i, drained i = none)
      (owner : applyAction l v a = some r) :
      Trace ds bs (.call id enter resume) (.atom a) s (resume s t v) .next g l r

variable {bs : Live} {ds : Linear.Table} {c : Body} {a : Plan} {s t : State}
    {x : Flow Int} {g : Prop} {l r : Frame}

theorem Trace.together (h : Trace ds bs c a s t x g l r) :
    Together bs (program ds) c a s t x g l r := by
  induction h with
  | skip owner eq => exact .skip owner eq
  | act step owner eq => exact .act step owner eq
  | check owner eq => exact .check owner eq
  | ret => exact .ret
  | give owner eq => exact .give owner eq
  | brk => exact .brk
  | cont => exact .cont
  | seq _ _ ih jh => exact .seq ih jh
  | stop _ exit ih => exact .stop ih exit
  | gate ok _ ih => exact .gate ok ih
  | yes ok _ ih => exact .yes ok ih
  | no ok _ ih => exact .no ok ih
  | again _ edge _ ih jh => exact .again ih edge jh
  | leave _ stop ih => exact .leave ih stop

  | call edge _ _ owner ih => exact .call ih.joint.payload owner edge.agree

theorem Trace.joint (h : Trace ds bs c a s t x g l r) :
    Joint (program ds) c a s t x g l r := h.together.joint

theorem Trace.final (h : Trace ds bs c a s t x g l r) (ok : Agree bs s l) :
    Agree bs t r := h.together.final ok

#print axioms Trace.together
#print axioms Trace.joint
#print axioms Trace.final
end Makoto.S1.Linear.Combined
