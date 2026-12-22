import CoreVCLoop

/-! Data behind a loop cut. A real execution preserves initialization at
every slot. A slot outside the syntactic footprint also keeps its value.
Only initialized, possibly written slots receive fresh binder versions. -/
namespace Makoto.S1.CoreVC.Loop
open Bridge Bridge.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Retains (i : Nat) (touched : Bool) (s t : State) : Prop where
  present : ∀ x, s i = some x → ∃ y, t i = some y
  same : touched = false → t i = s i

variable {i n : Nat} {s t u : State} {a b : Bool} {f : Schema.Func}
  {code : List Schema.Stmt} {p q : Cursor} {ρ : Env} {changed : Nat → Bool}

theorem Retains.trans (left : Retains i a s t) (right : Retains i b t u) :
    Retains i (a || b) s u := by
  refine ⟨?_,?_⟩
  · intro x h
    obtain ⟨y,seen⟩ := left.present x h
    exact right.present y seen
  · intro h
    simp at h
    exact (right.same h.2).trans (left.same h.1)

theorem footprint (run : execute f n code s = some t) (i : Nat) :
    Retains i (touches f i n code) s t := by
  induction n generalizing s t code with
  | zero => contradiction
  | succ n ih =>
    cases code with
    | nil => cases run; exact ⟨fun x seen => ⟨x,seen⟩,fun _ => rfl⟩
    | cons h rest =>
      rw [execute] at run
      obtain ⟨op,decoded,more⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨y,step,last⟩ := Option.bind_eq_some_iff.mp more
      rw [touches,decoded]
      refine Retains.trans ?_ (ih last)
      cases op with
      | write j k e checked fresh =>
        rw [perform] at step
        obtain ⟨x,_,step⟩ := Option.bind_eq_some_iff.mp step
        obtain ⟨_,done⟩ := guard_ok step
        cases done
        constructor
        · intro z seen
          by_cases eq : i = j
          · exact ⟨x,if_pos eq⟩
          · exact ⟨z,(if_neg eq).trans seen⟩
        · intro eq
          exact if_neg (by simpa using eq : i ≠ j)
      | check e =>
        rw [perform] at step
        obtain ⟨_,done⟩ := guard_ok step
        cases done
        exact ⟨fun x seen => ⟨x,seen⟩,fun _ => rfl⟩
      | branch e yes no =>
        rw [perform] at step
        obtain ⟨x,_,step⟩ := Option.bind_eq_some_iff.mp step
        obtain ⟨_,chosen⟩ := guard_ok step
        split at chosen
        · have one := ih chosen
          exact ⟨one.present,fun eq => one.same (by simp at eq; exact eq.1)⟩
        · have one := ih chosen
          exact ⟨one.present,fun eq => one.same (by simp at eq; exact eq.2)⟩

def Related (changed : Nat → Bool) (s t : State) := ∀ i, Retains i (changed i) s t

theorem Related.refl (changed : Nat → Bool) (s : State) : Related changed s s :=
  fun _ => ⟨fun _ h => ⟨_,h⟩,fun _ => rfl⟩

theorem advance {w : Cycle} {old : State} (before : Related (mark f n w) old s)
    (head : execute f n w.head s = some t) (body : execute f n w.body t = some u) :
    Related (mark f n w) old u := by
  intro i
  have steps := (footprint head i).trans (footprint body i)
  have both := (before i).trans steps
  exact ⟨both.present,fun unchanged => (steps.same unchanged).trans ((before i).same unchanged)⟩

theorem forget_scope (sc : Scoped p.path) :
    Scoped (forget p changed).path := by
  refine ⟨sc.1,?_⟩
  intro i x h
  unfold forget at h
  simp only at h
  split at h
  · contradiction
  · exact sc.2 i x h

theorem params_scope {ids : List Nat} (done : params f p ids = some q) (sc : Scoped p.path) :
    Scoped q.path := by
  induction ids generalizing p with
  | nil => cases done; exact sc
  | cons i rest ih =>
    rw [params] at done
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,stored,done⟩ := Option.bind_eq_some_iff.mp done
    exact ih done (declared_scope stored sc (fun _ h => nomatch h)).2

theorem cut_scope (done : cut f p changed = some q) (sc : Scoped p.path) : Scoped q.path :=
  params_scope done (forget_scope sc)

theorem refresh (done : cut f p changed = some q)
    (sc : Scoped p.path) (orig : Realizes p.path s ρ)
    (related : Related changed s t) (frame : Frame f t) :
    ∃ σ, Realizes q.path t σ := by
  have base : Realizes (forget p changed).path t ρ := by
    refine ⟨orig.1,orig.2.1,?_⟩
    intro i x h
    simp only [forget] at h
    split at h
    · contradiction
    · rename_i unchanged
      exact ((related i).same (Bool.eq_false_iff.mpr unchanged)).trans (orig.2.2 i x h)
  have active : ∀ i ∈ live f p changed, ∃ x, t i = some x := by
    intro i mem
    obtain ⟨_,present⟩ := List.mem_filter.mp mem
    obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp present).2
    exact (related i).present _ (orig.2.2 i v seen)
  exact (parameters done (forget_scope sc) base frame active).2

end Makoto.S1.CoreVC.Loop
