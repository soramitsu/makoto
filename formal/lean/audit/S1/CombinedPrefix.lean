import Soundness

/-! A finite cut can occur inside a child, after a sequence prefix, or
    after arbitrarily many rounds. Extend it without reselecting any
    previously executed branch or nondeterministic atomic transition.
    The statement applies to all S1 programs and all state/value types. -/
namespace Makoto.S1.Observation
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable {S V : Type}

/-- A derivation context. The last three indices describe the completion.
    Earlier siblings are the same runs in both observations. -/
inductive Fills (p : Program S V) : Code S V → S → S → Prop → S → Flow V → Prop → Prop where
  | hole {c s t x g} : Run p c s t x g → x ≠ .cut → Fills p c s s True t x g
  | left {a b s t u v g h k x} :
      Fills p a s t g u .next h → Run p b u v x k → x ≠ .cut →
      Fills p (.seq a b) s t g v x (h ∧ k)
  | stop {a b s t u g h x} :
      Fills p a s t g u x h → x ≠ .next → Fills p (.seq a b) s t g u x h
  | right {a b s t u v g h k x} :
      Run p a s t .next g → Fills p b t u h v x k →
      Fills p (.seq a b) s u (g ∧ h) v x (g ∧ k)
  | yes {a b test s t u g h x} : test s = true → Fills p a s t g u x h →
      Fills p (.branch test a b) s t g u x h
  | no {a b test s t u g h x} : test s = false → Fills p b s t g u x h →
      Fills p (.branch test a b) s t g u x h
  | again {a inv ord s t u v x y g h k} : Fills p a s t g u x h → back x = true →
      Run p (.loop inv ord a) u v y k → y ≠ .cut →
      Fills p (.loop inv ord a) s t (inv s ∧ g) v y (inv s ∧ h ∧ k)
  | leave {a inv ord s t u x g h} : Fills p a s t g u x h → back x = false →
      Fills p (.loop inv ord a) s t (inv s ∧ g) u (unwind x) (inv s ∧ h)
  | rest {a inv ord s t u v x y g h k} : Run p a s t x g → back x = true →
      Fills p (.loop inv ord a) t u h v y k →
      Fills p (.loop inv ord a) s u (inv s ∧ g ∧ h) v y (inv s ∧ g ∧ k)
  | call {i enter resume s t u g h v} :
      Fills p (p.lookup i).body (enter s) t g u (.ret v) h →
      Fills p (.call i enter resume) s t g (resume s u v) .next h
  | escape {i enter resume s t u x g h} :
      Fills p (p.lookup i).body (enter s) t g u x h → (∀ v, x ≠ .ret v) →
      Fills p (.call i enter resume) s t g u (Makoto.S1.escape i x) h

variable {p : Program S V} {c : Code S V} {s t u : S} {x y : Flow V} {g h : Prop}

theorem Fills.observations (link : Fills p c s t g u x h) :
    Run p c s t .cut g ∧ Run p c s u x h ∧ x ≠ .cut ∧ (h → g) := by
  induction link with
  | hole run done => exact ⟨.cut,run,done,fun _ => trivial⟩
  | left _ tail done ih =>
    exact ⟨.stop ih.1 (by simp),.seq ih.2.1 tail,done,fun ok => ih.2.2.2 ok.1⟩
  | stop _ exit ih =>
    exact ⟨.stop ih.1 (by simp),.stop ih.2.1 exit,ih.2.2⟩
  | right first _ ih =>
    exact ⟨.seq first ih.1,.seq first ih.2.1,ih.2.2.1,fun ok => ⟨ok.1,ih.2.2.2 ok.2⟩⟩
  | yes cond _ ih => exact ⟨.yes cond ih.1,.yes cond ih.2.1,ih.2.2⟩
  | no cond _ ih => exact ⟨.no cond ih.1,.no cond ih.2.1,ih.2.2⟩
  | again _ step rest done ih =>
    exact ⟨.leave ih.1 rfl,.repeatRound ih.2.1 step rest,done,
      fun ok => ⟨ok.1,ih.2.2.2 ok.2.1⟩⟩
  | @leave _ _ _ _ _ _ x _ _ _ stop ih =>
    refine ⟨.leave ih.1 rfl,.leave ih.2.1 stop,?_,fun ok => ⟨ok.1,ih.2.2.2 ok.2⟩⟩
    have done := ih.2.2.1
    cases x <;> simp_all [unwind] <;> split <;> simp
  | rest round step _ ih =>
    exact ⟨.repeatRound round step ih.1,.repeatRound round step ih.2.1,ih.2.2.1,
      fun ok => ⟨ok.1,ok.2.1,ih.2.2.2 ok.2.2⟩⟩
  | call _ ih => exact ⟨.propagate ih.1 (by simp),.call ih.2.1,by simp,ih.2.2.2⟩
  | @escape _ _ _ _ _ _ x _ _ _ miss ih =>
    refine ⟨.propagate ih.1 (by simp),.propagate ih.2.1 miss,?_,ih.2.2.2⟩
    have done := ih.2.2.1
    cases x <;> simp_all [Makoto.S1.escape]

theorem complete (term : Terminates p c s) (cut : Run p c s t .cut g) :
    ∃ u x h, Fills p c s t g u x h := by
  generalize eq : (Flow.cut : Flow V) = result at cut
  induction cut with
  | cut =>
    obtain ⟨_,_,_,run,done⟩ := term.completes
    exact ⟨_,_,_,.hole run done⟩
  | skip | act | error | check | abort | ret | brk | cont | call => contradiction
  | seq first _ _ ih =>
    cases term with
    | seq _ tail =>
      obtain ⟨_,_,_,link⟩ := ih (tail _ _ first) eq
      exact ⟨_,_,_,.right first link⟩
  | stop _ _ ih =>
    cases term with
    | seq head tail =>
      obtain ⟨_,x,_,link⟩ := ih head eq
      by_cases next : x = .next
      · subst x
        obtain ⟨_,_,_,rest,done⟩ := (tail _ _ link.observations.2.1).completes
        exact ⟨_,_,_,.left link rest done⟩
      · exact ⟨_,_,_,.stop link next⟩
  | yes cond _ ih =>
    cases term with
    | yes _ arm =>
      obtain ⟨_,_,_,link⟩ := ih arm eq
      exact ⟨_,_,_,.yes cond link⟩
    | no bad => rw [cond] at bad; contradiction
  | no cond _ ih =>
    cases term with
    | no _ arm =>
      obtain ⟨_,_,_,link⟩ := ih arm eq
      exact ⟨_,_,_,.no cond link⟩
    | yes bad => rw [cond] at bad; contradiction
  | repeatRound first again _ _ ih =>
    cases term with
    | loop _ rest =>
      obtain ⟨_,_,_,link⟩ := ih (rest _ _ _ first again) eq
      exact ⟨_,_,_,.rest first again link⟩
  | @leave _ _ _ x _ _ _ _ _ ih =>
    have stop : Flow.cut = x := by
      cases x with
      | brk n | cont n => cases n <;> contradiction
      | _ => first | rfl | contradiction
    cases term with
    | loop round rest =>
      obtain ⟨_,y,_,link⟩ := ih round stop
      cases step : back y with
      | false => exact ⟨_,_,_,.leave link step⟩
      | true =>
        obtain ⟨_,_,_,ran,done⟩ := (rest _ _ _ link.observations.2.1 step).completes
        exact ⟨_,_,_,.again link step ran done⟩
  | @propagate _ _ x _ _ _ _ _ _ ih =>
    have stop : Flow.cut = x := by cases x <;> first | rfl | contradiction
    cases term with
    | call child =>
      obtain ⟨_,y,_,link⟩ := ih child stop
      by_cases answer : ∃ v, y = .ret v
      · obtain ⟨v,rfl⟩ := answer
        exact ⟨_,_,_,.call link⟩
      · exact ⟨_,_,_,.escape link (by simpa using answer)⟩

def Progress (p : Program S V) :=
  ∀ i s, (p.lookup i).pre s → (p.lookup i).total = true →
    ∀ t g, Run p (p.lookup i).body s t .cut g →
      g ∧ ∃ u v h, Fills p (p.lookup i).body s t g u (.ret v) h ∧ h ∧ (p.lookup i).post s u v

theorem progress (safe : Correct p) : Progress p := by
  intro i s adm total t g ran
  obtain ⟨u,x,h,link⟩ := complete (safe.total i s adm total).1 ran
  obtain ⟨_,whole,done,prior⟩ := link.observations
  obtain ⟨ok,answer⟩ := safe.safe i s adm u x h whole
  obtain ⟨v,rfl,post⟩ := answer.resolve_left done
  exact ⟨prior ok,u,v,h,link,ok,post⟩

#print axioms Fills.observations
#print axioms complete
#print axioms progress
end Makoto.S1.Observation
