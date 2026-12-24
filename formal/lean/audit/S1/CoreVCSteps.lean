import CoreVCStore

/-! The generator preserves scope on every path. For each realized input
the selected concrete path finishes in the symbolic output at every
sufficient depth. Earlier valuations survive local shadowing. -/
namespace Makoto.S1.CoreVC
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev Run := Nat → State → Option State

def Preserves (f : Schema.Func) (s t : State) :=
  ∀ i, i < f.params.length → t i = s i

def PrefixValues (p : Path) (ρ σ : Env) := ∀ i, i < p.decls.length → ρ i = σ i

structure Refines (f : Schema.Func) (n : Nat) (run : Run) (p : Cursor) (q : Report) : Prop where
  prior : p.path.decls <+: q.out.path.decls
  scope : Scoped p.path → Scoped q.out.path
  safe : ∀ {s : State} {ρ : Env}, Scoped p.path → Valid q.goals →
    Frame f s → Realizes p.path s ρ →
    ∃ t σ, (∀ m, n ≤ m → run m s = some t) ∧ Frame f t ∧ Preserves f s t ∧
      Realizes q.out.path t σ ∧ PrefixValues p.path ρ σ

theorem guard_ok {P : Prop} [Decidable P] {α : Type} {x : α}
    {k : Unit → Option α} (done : (guard P : Option Unit).bind k = some x) :
    P ∧ k () = some x := by
  by_cases h : P
  · exact ⟨h,by simpa [guard,h] using done⟩
  · simp [guard,h,failure] at done

def runAction (f : Schema.Func) (op : Action) : Run := fun n => perform (execute f n) op

variable {f : Schema.Func} {p u : Cursor} {n i site : Nat} {k : Scalar} {q : Report}
  {e : Expr} {checked fresh : Bool} {v : Term}

private def Justifies (f : Schema.Func) (p : Cursor) (k : Scalar) (e : Expr) (v : Term)
    (goals : List Goal) :=
  ∀ {s : State} {ρ : Env}, Frame f s → Realizes p.path s ρ → Valid goals →
    eval s none e = some (v.val ρ) → k.fits (v.val ρ)

private theorem write_step {gs : List Goal}
    (dest : f.params.length ≤ i) (read : emitExpr p.path none e = some v)
    (just : Justifies f p k e v gs) (done : declare f p i k (some v) = some u) :
    Refines f n (runAction f (.write i k e checked fresh)) p ⟨u,gs⟩ := by
  have declared := (declaration done).1
  obtain ⟨_,name,eq⟩ := declaration done
  have scOut (sc : Scoped p.path) : Scoped u.path :=
    (declared_scope done sc (by
      intro t h
      cases h
      exact (source sc read).1)).2
  refine ⟨by rw [show (Report.mk u gs).out = u from rfl,eq]; exact List.prefix_append _ _,
    scOut,?_⟩
  intro s ρ sc valid frame real
  obtain ⟨sv,evalEq⟩ := source sc read
  have hx := evalEq real
  have range := just frame real valid hx
  obtain ⟨σ,ok,same⟩ := declared_value done sc real (by
    intro t h
    cases h
    exact ⟨sv,rfl⟩) range
  refine ⟨_,σ,?_,frame_set frame declared range,?_,ok,same⟩
  · intro m _
    simp [runAction,perform,hx,guard,range]
  · intro j hj
    exact if_neg (by omega : j ≠ i)

theorem write_sound (done : emitAction f site (generate f n) p (.write i k e checked fresh) =
    some q) : Refines f n (runAction f (.write i k e checked fresh)) p q := by
  rw [emitAction] at done
  obtain ⟨valid,done⟩ := guard_ok done
  have dest := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp valid).1
  obtain ⟨t,read,done⟩ := Option.bind_eq_some_iff.mp done
  cases checked with
  | false =>
    simp only [Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at done
    obtain ⟨ok,done⟩ := guard_ok done
    obtain ⟨u,stored,done⟩ := Option.bind_eq_some_iff.mp done
    cases done
    refine write_step dest read ?_ stored
    intro s ρ frame _ _ evalEq
    exact plain_fit frame ok evalEq
  | true =>
    cases k with
    | flag => contradiction
    | num ty =>
      simp only [if_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at done
      obtain ⟨u,stored,done⟩ := Option.bind_eq_some_iff.mp done
      cases done
      refine write_step dest read ?_ stored
      intro s ρ _ real valid _
      exact fits_bound.mp (discharge (valid _ List.mem_cons_self) real)

theorem check_sound (done : emitAction f site (generate f n) p (.check e) = some q) :
    Refines f n (runAction f (.check e)) p q := by
  rw [emitAction] at done
  obtain ⟨t,read,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  refine ⟨List.prefix_refl _,?_,?_⟩
  · intro sc
    apply extend sc
    intro v m
    cases List.mem_singleton.mp m
    exact (source sc read).1
  · intro s ρ sc valid frame real
    have proved : t.val ρ = 1 := discharge (valid _ List.mem_cons_self) real
    have eq := (source sc read).2 real
    rw [proved] at eq
    refine ⟨s,ρ,?_,frame,fun _ _ => rfl,learn real ?_,fun _ _ => rfl⟩
    · intro m _
      simp [runAction,perform,eq,guard]
    · intro v m
      cases List.mem_singleton.mp m
      exact proved

end Makoto.S1.CoreVC
