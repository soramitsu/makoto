import MutEdges

/-! At a return check the result and every final loan value against the
procedure entry snapshot. A continue uses the chosen loop's snapshot. -/
namespace Makoto.S1.Mutable
open Bridge Emit

private def exitResult (p : Cursor) : Option Arg → Option (Option Term)
  | none => some none
  | some a => if wordArg a then some <$> argument p.path a else none

def finishGoals (f : Fn) (entry : Scope) (site : Nat) (result : Option Arg) :
    Extended.Engine := fun _ p => do
  guard (f.returnsWord == result.isSome)
  let r ← exitResult p result
  let qs ← f.base.ensures.mapM (expr (pair entry p.path.vars) r)
  return ⟨none,[],(bundle p f.base site "postcondition" qs false).supply⟩

variable {ds : Table} {id site depth : Nat} {f : Fn} {entry : Scope} {result : Option Arg}

theorem finish_sound : Sound ds id f entry (.ret site result) (finishGoals f entry site result) := by
  intro k p out done
  simp only [finishGoals,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨_,word,r,ret,qs,compiled,rfl⟩ := done
  simp [guard] at word
  refine ⟨fun ok => bundle_prior ok,by simp [Extended.Ready],?_⟩
  intro s old ρ ok _ _ h
  have goals := bundle_holds ok h.real.1 h.real.2.1
  have args := h.saved.paired h.vars
  rw [execute]
  apply Local.primitive (caller := (id,old))
  · cases result <;> rfl
  cases result with
  | none =>
    cases ret
    rw [finish,wp]
    refine ⟨Emit.Frame.refl,h.frame,h.frame,by decide,?_⟩
    rw [word]
    exact (expr_list (v := none) args (by simp) compiled).mpr goals
  | some a =>
    rw [exitResult] at ret
    split at ret
    case isFalse => contradiction
    rename_i allowed
    obtain ⟨v,assigned,rfl⟩ := Option.map_eq_some_iff.mp ret
    obtain ⟨ready,value⟩ := argument_value h.real assigned
    have safe := h.word allowed assigned
    have known : ∀ t, some v = some t →
        some (read s a) = some (t.val ρ) ∧ wf (t.val ρ) := by
      intro t eq
      cases eq
      rw [value]
      exact ⟨rfl,safe⟩
    rw [finish]
    apply enabled_wp ready
    rw [wp]
    refine ⟨Emit.Frame.refl,h.frame,h.frame,safe,?_⟩
    rw [word]
    exact (expr_list args known compiled).mpr goals

theorem stop_sound : Sound ds id f entry (.brk site depth) (Extended.stopAt depth) := by
  intro k p r done
  unfold Extended.stopAt at done
  split at done
  case isFalse => contradiction
  cases done
  refine ⟨fun h => h,?_,?_⟩
  · intro sc
    refine ⟨by simp,?_⟩
    intro d q mem
    cases List.mem_singleton.mp mem
    exact ⟨List.prefix_rfl,sc⟩
  · intro s old ρ _ _ _ ctx
    exact Local.brk ⟨Emit.Frame.refl,ctx.frame,_,_,List.mem_cons_self,ctx.real,fun _ _ => rfl⟩

theorem resume_sound :
    Sound ds id f entry (.cont site depth) (Extended.resumeAt f.base site depth) := by
  intro k p r done
  simp only [Extended.resumeAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨fr,found,w,checked,rfl⟩ := done
  refine ⟨fun ok => (Extended.checked_back checked ok).1,by simp [Extended.Ready],?_⟩
  intro s old ρ ok _ _ ctx
  exact Local.cont ⟨Emit.Frame.refl,ctx.frame,fr,found,
    (Extended.checked_back checked ok).2 ctx.frame.typed ctx.real⟩

end Makoto.S1.Mutable
