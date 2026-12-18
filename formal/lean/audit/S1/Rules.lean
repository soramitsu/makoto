import Control

namespace Makoto.S1

variable {S V : Type} {p : Program S V}
abbrev Post (S V : Type) := S → Flow V → Prop

def accepts (Q : Post S V) (s : S) : Flow V → Prop
  | .cut => True
  | .fault _ => False
  | x => Q s x

def returns (f : Function S V) (old : S) : Post S V
  | t, .ret v => f.post old t v
  | _, _ => False

def thenPost (rest : S → Prop) (Q : Post S V) : Post S V
  | t, .next => rest t
  | t, x => Q t x

def loopPost (total : Bool) (inv : S → Prop) (ord : Order S) (before : S)
    (Q : Post S V) (t : S) (x : Flow V) : Prop :=
  if back x then inv t ∧ (total = true → ord.less t before)
  else Q t (unwind x)

/-- A structural verification-condition generator. This definition only
visits the finite syntax. A recursive call uses its declaration, a loop
uses one arbitrary pre-head, and every possible post-state is fresh. -/
def wp (p : Program S V) (caller : Nat × S) : Code S V → Post S V → S → Prop
  | .skip, Q, s => Q s .next
  | .act op, Q, s => op.domain s ∧ ∀ t, op.post s t → Q t .next
  | .check a, Q, s => a s ∧ Q s .next
  | .abort _, _, _ => False
  | .ret v, Q, s => Q s (.ret (v s))
  | .brk n, Q, s => Q s (.brk n)
  | .cont n, Q, s => Q s (.cont n)
  | .seq a b, Q, s => wp p caller a (thenPost (wp p caller b Q) Q) s
  | .branch test a b, Q, s =>
      (test s = true → wp p caller a Q s) ∧ (test s = false → wp p caller b Q s)
  | .loop inv ord a, Q, s =>
      inv s ∧ ∀ u, inv u →
        wp p caller a (loopPost (p.lookup caller.1).total inv ord u Q) u
  | .call id enter resume, Q, s =>
      (p.lookup id).pre (enter s) ∧
      ((p.lookup caller.1).total = true →
        (p.lookup id).total = true ∧ p.order.less (id,enter s) caller) ∧
      ∀ t v, (p.lookup id).post (enter s) t v → Q (resume s t v) .next

def AllGoals (p : Program S V) : Prop :=
  ∀ id s, (p.lookup id).pre s →
    wp p (id,s) (p.lookup id).body (returns (p.lookup id) s) s

theorem back_ok {total : Bool} {inv : S → Prop} {ord : Order S} {s t : S}
    {Q : Post S V} {x : Flow V} (again : back x = true)
    (ok : accepts (loopPost total inv ord s Q) t x) :
    inv t ∧ (total = true → ord.less t s) := by
  cases x <;> simp_all [back, accepts, loopPost] <;> split at * <;> simp_all

private theorem exit_ok {total : Bool} {inv : S → Prop} {ord : Order S} {s t : S}
    {Q : Post S V} {x : Flow V} (stop : back x = false)
    (ok : accepts (loopPost total inv ord s Q) t x) :
    accepts Q t (unwind x) := by
  cases x <;> try first | contradiction | exact ok | exact trivial
  · rename_i n
    cases n <;> exact ok
  · rename_i n
    cases n <;> first | contradiction | exact ok

/-- Induction on an arbitrary observation handles recursion even when
there is no termination claim. In particular a bad assertion cannot be
hidden by divergence later in the same call. -/
theorem run_safe (goals : AllGoals p) {c : Code S V} {s t : S} {x : Flow V} {g : Prop}
    (r : Run p c s t x g) :
    ∀ caller Q, wp p caller c Q s → g ∧ accepts Q t x := by
  induction r with
  | cut => exact fun _ _ _ => ⟨trivial,trivial⟩
  | skip | ret | brk | cont => exact fun _ _ h => ⟨trivial,h⟩
  | check => exact fun _ _ h => h
  | abort => exact fun _ _ h => False.elim h
  | @act s t op h =>
    intro caller Q w
    obtain ⟨u,eq,post⟩ := (op.valid s w.1).2 _ h
    cases eq
    exact ⟨trivial,w.2 _ post⟩
  | @error s op e h =>
    intro caller Q w
    obtain ⟨_,eq,_⟩ := (op.valid s w.1).2 _ h
    contradiction
  | seq _ _ left right =>
    intro caller Q w
    rw [wp] at w
    obtain ⟨h,next⟩ := left caller _ w
    obtain ⟨h',ok⟩ := right caller Q next
    exact ⟨⟨h,h'⟩,ok⟩
  | @stop _ _ _ _ x _ _ stop left =>
    intro caller Q w
    rw [wp] at w
    obtain ⟨h,ok⟩ := left caller _ w
    exact ⟨h, by cases x <;> first | contradiction | exact ok⟩
  | yes cond _ arm => exact fun caller Q w => arm caller Q (w.1 cond)
  | no cond _ arm => exact fun caller Q w => arm caller Q (w.2 cond)
  | repeatRound _ again _ round rest =>
    intro caller Q w
    obtain ⟨h,ok⟩ := round caller _ (w.2 _ w.1)
    obtain ⟨h',next⟩ := rest caller Q ⟨(back_ok again ok).1,w.2⟩
    exact ⟨⟨w.1,h,h'⟩,next⟩
  | leave _ stop round =>
    intro caller Q w
    obtain ⟨h,ok⟩ := round caller _ (w.2 _ w.1)
    exact ⟨⟨w.1,h⟩,exit_ok stop ok⟩
  | call _ child =>
    intro caller Q w
    obtain ⟨h,ok⟩ := child _ _ (goals _ _ w.1)
    exact ⟨h,w.2.2 _ _ ok⟩
  | @propagate _ _ x _ _ _ _ _ stop child =>
    intro caller Q w
    obtain ⟨h,ok⟩ := child _ _ (goals _ _ w.1)
    refine ⟨h,?_⟩
    cases x <;> simp_all [escape, accepts, returns]

end Makoto.S1
