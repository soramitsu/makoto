import FlowEdges

namespace Makoto.S1.Bridge.Extended
open Emit Total

variable {ds : Table} {id site depth : Nat} {f : Proc} {fr : Target} {p : Cursor}
    {w : Supply} {r : Paths} {s : State} {ρ : Env}

def checkBack (f : Proc) (site : Nat) (fr : Target) (p : Cursor) : Option Supply := do
  let ts ← fr.qs.mapM (expr p.path.vars none)
  let now ← fr.rank.mapM (expr p.path.vars none)
  return (backEdge p f site ts fr.old now).supply

def fall (f : Proc) (site : Nat) (fr : Target) (r : Paths) : Option Supply :=
  match r.normal with
  | some b => checkBack f site fr ⟨b,r.supply⟩
  | none => some r.supply

def stopAt (depth : Nat) : Engine := fun k p =>
  if depth < k.length then some ⟨none,[(depth,p.path)],p.supply⟩ else none

def resumeAt (f : Proc) (site depth : Nat) : Engine := fun k p => do
  let fr ← k[depth]?
  let u ← checkBack f site fr p
  return ⟨none,[],u⟩

theorem checked_back (done : checkBack f site fr p = some w) (ok : Proved w) :
    Proved p.supply ∧ ∀ {s ρ}, Typed f s → Realizes p.path s ρ →
      clauses s none fr.qs ∧ rankDefined s fr.rank ∧
      Tuple.Less (rankValues s fr.rank) (fr.old.map (Term.val ρ)) := by
  simp only [checkBack,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨ts,compiled,now,after,rfl⟩ := done
  exact ⟨prior_back ok,fun ty live => back_valid live ty compiled after ok⟩

theorem fall_prior (done : fall f site fr r = some w) (ok : Proved w) : Proved r.supply := by
  unfold fall at done
  split at done
  · exact (checked_back done ok).1
  · cases done; exact ok

theorem fall_descent {b : Path} {k : Stack} (done : fall f site fr r = some w) (ok : Proved w)
    (next : r.normal = some b) (typed : Typed f s) (real : Realizes b s ρ) :
    Descent (fr :: k) 0 s ρ := by
  rw [fall,next] at done
  exact ⟨fr,rfl,(checked_back done ok).2 typed real⟩

theorem stop_sound : Sound ds id f (.brk site depth) (stopAt depth) := by
  intro k p r done
  unfold stopAt at done
  split at done
  · cases done
    refine ⟨fun h => h,?_,?_⟩
    · intro sc
      refine ⟨by simp,?_⟩
      intro d q mem
      cases List.mem_singleton.mp mem
      exact ⟨List.prefix_rfl,sc⟩
    · intro s old ρ _ _ _ ty frame live _
      exact brk ⟨ty,frame,_,_,List.mem_cons_self,live,fun _ _ => rfl⟩
  · contradiction

theorem resume_sound : Sound ds id f (.cont site depth) (resumeAt f site depth) := by
  intro k p r done
  simp only [resumeAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨fr,found,w,checked,rfl⟩ := done
  refine ⟨fun ok => (checked_back checked ok).1,by simp [Ready],?_⟩
  intro s old ρ ok _ _ ty frame live _
  exact cont ⟨ty,frame,fr,found,(checked_back checked ok).2 ty live⟩

def localExits (xs : List (Nat × Path)) : List Path :=
  xs.filterMap fun (d,q) => if d = 0 then some q else none

def outward (xs : List (Nat × Path)) : List (Nat × Path) :=
  xs.filterMap fun
    | (0,_) => none
    | (d+1,q) => some (d,q)

theorem local_mem {q : Path} {xs : List (Nat × Path)} :
    q ∈ localExits xs ↔ (0,q) ∈ xs := by
  simp [localExits,List.mem_filterMap]

theorem outer_mem {q : Path} {xs : List (Nat × Path)} :
    (depth,q) ∈ outward xs ↔ (depth+1,q) ∈ xs := by
  rw [outward,List.mem_filterMap]
  constructor
  · rintro ⟨⟨_|d,b⟩,mem,h⟩
    · contradiction
    · cases h
      exact mem
  · exact fun mem => ⟨_,mem,rfl⟩

end Makoto.S1.Bridge.Extended
