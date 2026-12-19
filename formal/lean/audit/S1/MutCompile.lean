import MutLoop
import MutBranch
import MutJumps

/-! Compose the loan rules using the same ordered paths and jump targets
as the value-parameter compiler. Check the scope of each leaf before its
symbols can be used, including leaves on unreachable arms. -/
namespace Makoto.S1.Mutable
open Bridge Emit
open Extended (Engine Reach FitsStack checked sequence)

private def single (ds : Table) (id : Nat) (f : Fn) (entry : Scope) (a : Step) : Engine :=
  fun _ p => do
    let q ← leaf ds id f a entry p
    let r ← arm f p q
    return ⟨some r.path,[],r.supply⟩

def run (ds : Table) (id : Nat) (f : Fn) (entry : Scope) : Cmd → Engine
  | .skip => fun _ p => some ⟨some p.path,[],p.supply⟩
  | .atom a => single ds id f entry a
  | .ret site r => finishGoals f entry site r
  | .brk _ d => Extended.stopAt d
  | .cont site d => Extended.resumeAt f.base site d
  | .seq a b => sequence (run ds id f entry a) (run ds id f entry b)
  | .branch _ test a b => checked (argKind f.base test == some true)
    (Extended.branch f.base test (run ds id f entry a) (run ds id f entry b))
  | .loop site a test qs rank b => checked (argKind f.base test == some true && !rank.isEmpty)
    (iterate f site test qs rank (touched a b) (run ds id f entry a) (run ds id f entry b))

variable {ds : Table} {id : Nat} {f : Fn} {entry : Scope}

theorem single_sound (member : ds[id]? = some (.proc f)) (a : Step) :
    Sound ds id f entry (.atom a) (single ds id f entry a) := by
  intro k p r done
  simp only [single,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨q,step,z,safe,rfl⟩ := done
  obtain ⟨pre,sc,eq,_⟩ := arm_shape safe
  have works (ok : Proved z.supply) := leaf_sound member step (eq ▸ ok)
  refine ⟨fun ok => (works ok).1,?_,?_⟩
  · intro _
    refine ⟨?_,by simp⟩
    intro v vq
    cases vq
    exact ⟨pre,sc⟩
  · intro s old ρ ok _ prior ctx
    apply ((works ok).2 prior ctx).mono
    rintro t x ⟨rfl,fr,σ,next,_,hist⟩
    exact ⟨fr,next.frame,_,σ,rfl,arm_real safe next.real,hist⟩

theorem sequence_sound {a b : Cmd} {ea eb : Engine}
    (first : Sound ds id f entry a ea) (rest : Sound ds id f entry b eb) :
    Sound ds id f entry (.seq a b) (sequence ea eb) := by
  intro k p out done
  simp only [sequence,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨l,left,q,atQ,r,right,rfl⟩ := done
  have fst := first left
  have snd := rest right
  refine ⟨fun ok => fst.prior (snd.prior ok),?_,?_⟩
  · intro sc
    have ready := fst.ready sc
    obtain ⟨pre,sq⟩ := ready.1 _ atQ
    have tail := snd.ready sq
    have trans {z} (h : Reach q z) : Reach p.path z := ⟨pre.trans h.1,h.2⟩
    constructor
    · exact fun z h => trans (tail.1 z h)
    · intro d z m
      exact (List.mem_append.mp m).elim (ready.2 d z) (fun mem => trans (tail.2 d z mem))
  intro s old ρ valid fits prior ctx
  obtain ⟨pre,sq⟩ := (fst.ready ctx.scope).1 _ atQ
  have stack : FitsStack k q := fun _ m y h => (fits _ m y h).mono pre.length_le
  rw [execute]
  apply Local.seq (fst.execute (snd.prior valid) fits prior ctx)
  · rintro t ⟨fr,frame,z,σ,here,reached,ext⟩
    cases Option.some.inj (here.symm.trans atQ)
    apply (snd.execute valid stack prior (ctx.advance frame sq reached pre.length_le ext)).mono
    rintro u x ⟨changed,final,path⟩
    refine ⟨(left_frame fr b).trans (right_frame a changed),final,?_⟩
    by_cases nx : x = .next
    · subst x
      obtain ⟨y,τ,atY,reach,keep⟩ := path
      exact ⟨y,τ,atY,reach,fun i hi => (ext i hi).trans
        (keep i (Nat.lt_of_lt_of_le hi pre.length_le))⟩
    · exact Edge.forward nx fits pre.length_le ext (fun _ m => List.mem_append_right _ m) path
  · rintro t x nx ⟨fr,frame,h⟩
    exact ⟨left_frame fr b,frame,Edge.forward nx fits (Nat.le_refl _) (fun _ _ => rfl)
      (fun _ m => List.mem_append_left _ m) h⟩

private theorem checked_sound {ok : Bool} {c : Cmd} {e : Engine}
    (h : ok = true → Sound ds id f entry c e) : Sound ds id f entry c (checked ok e) := by
  cases ok
  · intro k p r done
    contradiction
  · exact h rfl

theorem run_sound (member : ds[id]? = some (.proc f)) (cmd : Cmd) :
    Sound ds id f entry cmd (run ds id f entry cmd) := by
  induction cmd with
  | skip =>
    intro k p r done
    rw [run] at done
    cases done
    refine ⟨fun h => h,?_,?_⟩
    · intro sc
      refine ⟨?_,by simp⟩
      intro v eq
      cases eq
      exact ⟨List.prefix_rfl,sc⟩
    · intro s old ρ _ _ _ h
      apply Local.primitive (caller := (id,old)) rfl
      rw [execute,wp]
      exact ⟨Emit.Frame.refl,h.frame,_,ρ,rfl,h.real,fun _ _ => rfl⟩
  | atom a => exact single_sound member a
  | ret => exact finish_sound
  | brk => exact stop_sound
  | cont => exact resume_sound
  | branch _ _ _ _ left right =>
    exact checked_sound fun h => branch_sound (beq_iff_eq.mp h) left right
  | loop _ _ _ _ _ _ head body =>
    exact checked_sound fun h => loop_sound (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1) head body
  | seq _ _ left right => exact sequence_sound left right

end Makoto.S1.Mutable
