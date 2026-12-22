import CoreVCMixed

/-! A precise footprint for nested control and the stronger loop-cut
invariant needed inside an outer loop or branch. The original names
remain in scope and keep their values after any number of refreshes. -/
namespace Makoto.S1.CoreVC.Calls.Mixed
open Bridge Bridge.Emit
open Loop (Retains Related Cycle cut forget live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {i d n : Nat} {s t u : State} {f : Schema.Func} {run : Runner}
    {code : List Schema.Stmt} {w : Cycle} {p q : Cursor} {ρ : Env} {changed : Nat → Bool}

private theorem repeat_footprint {body : Block}
    (ih : ∀ {ss a b}, body ss a = some b → Retains i (writes f i n ss) a b)
    (done : iterate body w d s = some t) : Retains i (mark f n w i) s t := by
  induction d generalizing s with
  | zero => contradiction
  | succ d next =>
    rw [iterate] at done
    obtain ⟨a,first,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨x,_,done⟩ := Option.bind_eq_some_iff.mp done
    have head := ih first
    split at done
    · cases done
      exact ⟨head.present,fun h => head.same (by simp [mark] at h; exact h.1)⟩
    · obtain ⟨_,done⟩ := guard_ok done
      obtain ⟨v,last,ran⟩ := Option.bind_eq_some_iff.mp done
      have round := head.trans (ih last)
      have tail := next ran
      exact ⟨(round.trans tail).present,fun h => (tail.same h).trans (round.same h)⟩

theorem footprint (done : execute run f d n code s = some t) (i : Nat) :
    Retains i (writes f i n code) s t := by
  induction n generalizing s t code with
  | zero => contradiction
  | succ n ih =>
    cases code with
    | nil => cases done; exact ⟨fun x seen => ⟨x,seen⟩,fun _ => rfl⟩
    | cons a rest =>
      rw [execute] at done
      obtain ⟨op,read,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨v,head,last⟩ := Option.bind_eq_some_iff.mp done
      rw [writes,read]
      refine Retains.trans ?_ (ih last)
      have update (j : Nat) (x : Int) : Retains i (i == j) s (Bridge.set s j x) := by
        constructor
        · intro y seen
          by_cases eq : i = j
          · exact ⟨x,if_pos eq⟩
          · exact ⟨y,(if_neg eq).trans seen⟩
        · intro eq
          exact if_neg (by simpa using eq : i ≠ j)
      cases op with
      | cycle w => exact repeat_footprint (fun h => ih h) head
      | basic a =>
        rw [performOp] at head
        cases a with
        | inr c =>
          rw [step,call] at head
          obtain ⟨_,_,head⟩ := Option.bind_eq_some_iff.mp head
          obtain ⟨⟨_,x⟩,_,head⟩ := Option.bind_eq_some_iff.mp head
          obtain ⟨_,_,head⟩ := Option.bind_eq_some_iff.mp head
          obtain ⟨_,head⟩ := guard_ok head
          cases head
          exact update c.dst x
        | inl a =>
          rw [step] at head
          cases a with
          | write j k e b fresh =>
            rw [perform] at head
            obtain ⟨x,_,head⟩ := Option.bind_eq_some_iff.mp head
            obtain ⟨_,head⟩ := guard_ok head
            cases head
            exact update j x
          | check e =>
            rw [perform] at head
            obtain ⟨_,head⟩ := guard_ok head
            cases head
            exact ⟨fun x seen => ⟨x,seen⟩,fun _ => rfl⟩
          | branch e a b =>
            rw [perform] at head
            obtain ⟨_,_,head⟩ := Option.bind_eq_some_iff.mp head
            obtain ⟨_,chosen⟩ := guard_ok head
            split at chosen
            · have one := ih chosen
              exact ⟨one.present,fun eq => one.same (by simp at eq; exact eq.1)⟩
            · have one := ih chosen
              exact ⟨one.present,fun eq => one.same (by simp at eq; exact eq.2)⟩

theorem advance {old : State} (before : Related (mark f n w) old s)
    (head : execute run f d n w.head s = some t)
    (body : execute run f d n w.body t = some u) : Related (mark f n w) old u :=
  fun j =>
    let pair := (footprint head j).trans (footprint body j)
    ⟨((before j).trans pair).present,fun h => (pair.same h).trans ((before j).same h)⟩

private theorem extends_params {ids : List Nat} (done : params f p ids = some q) :
    p.path.decls <+: q.path.decls := by
  induction ids generalizing p with
  | nil => cases done; exact List.prefix_refl _
  | cons i rest ih =>
    rw [params] at done
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,stored,next⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,_,rfl⟩ := declaration stored
    exact (List.prefix_append _ _).trans (ih next)

theorem extends_cut (done : cut f p changed = some q) : p.path.decls <+: q.path.decls :=
  extends_params (p := forget p changed) done

private theorem supply {indices : List Nat} (done : params f p indices = some q)
    (sc : Scoped p.path) (real : Realizes p.path s ρ) (frame : Frame f s)
    (haveArgs : ∀ i ∈ indices, ∃ x, s i = some x) :
    ∃ σ, Realizes q.path s σ ∧ PrefixValues p.path ρ σ := by
  induction indices generalizing p ρ with
  | nil =>
    cases done
    exact ⟨ρ,real,fun _ _ => rfl⟩
  | cons i rest ih =>
    rw [params] at done
    obtain ⟨ty,src,more⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨u,stored,next⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨x,read⟩ := haveArgs i List.mem_cons_self
    obtain ⟨k,slotEq,range⟩ := frame i x read
    cases Option.some.inj (slotEq.symm.trans src)
    obtain ⟨σ,ok,same⟩ := declared_value stored sc real (fun _ h => nomatch h) range
    have idem : Bridge.set s i x = s := by
      funext j
      by_cases h : j = i <;> simp [Bridge.set,h,read]
    rw [idem] at ok
    have more := declared_scope stored sc (fun _ h => nomatch h)
    obtain ⟨τ,final,stable⟩ := ih next more.2 ok
      (fun j m => haveArgs j (List.mem_cons_of_mem _ m))
    exact ⟨τ,final,fun j h => (same j h).trans (stable j (Nat.lt_of_lt_of_le h more.1.length_le))⟩

theorem refresh (done : cut f p changed = some q)
    (sc : Scoped p.path) (orig : Realizes p.path s ρ)
    (related : Related changed s t) (frame : Frame f t) :
    ∃ σ, Realizes q.path t σ ∧ PrefixValues p.path ρ σ := by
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
  exact supply (p := forget p changed) done (Loop.forget_scope sc) base frame active

#print axioms footprint
#print axioms refresh
end Makoto.S1.CoreVC.Calls.Mixed
