import CoreVCLoopTable

/-! Budget-free meaning of a scalar body containing while statements.
All successful runs agree. Existence comes from the independent induction
on the decreasing tuple, not from a supplied execution witness. -/
namespace Makoto.S1.CoreVC.Loop
open Bridge Windows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {f : Schema.Func} {w : Cycle} {s t : State} {n m d k : Nat}
    {ss : List Schema.Stmt} {code : List Segment} {b : Body} {args : List Int}

theorem exec_mono (budget : n ≤ m) (done : execute f n ss s = some t) :
    execute f m ss s = some t := by
  induction n generalizing s t ss m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have le := Nat.le_of_succ_le_succ budget
      cases ss with
      | nil => exact done
      | cons a tail =>
        rw [execute] at done ⊢
        obtain ⟨op,read,done⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨u,first,last⟩ := Option.bind_eq_some_iff.mp done
        refine Option.bind_eq_some_iff.mpr ⟨op,read,Option.bind_eq_some_iff.mpr ⟨u,?_,ih le last⟩⟩
        cases op with
        | write | check => exact first
        | branch e yes no =>
          rw [perform] at first ⊢
          obtain ⟨x,seen,first⟩ := Option.bind_eq_some_iff.mp first
          obtain ⟨z,ok,first⟩ := Option.bind_eq_some_iff.mp first
          exact Option.bind_eq_some_iff.mpr ⟨x,seen,Option.bind_eq_some_iff.mpr ⟨z,ok,ih le first⟩⟩

theorem iterate_mono (budget : n ≤ m) (ticks : d ≤ k) (done : iterate f n w d s = some t) :
    iterate f m w k s = some t := by
  induction d generalizing s k with
  | zero => contradiction
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [iterate] at done ⊢
      obtain ⟨u,head,done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨x,seen,done⟩ := Option.bind_eq_some_iff.mp done
      refine Option.bind_eq_some_iff.mpr ⟨u,exec_mono budget head,
        Option.bind_eq_some_iff.mpr ⟨x,seen,?_⟩⟩
      by_cases h : x = 0
      · rw [if_pos h] at done ⊢
        exact done
      · rw [if_neg h] at done ⊢
        obtain ⟨z,ok,done⟩ := Option.bind_eq_some_iff.mp done
        refine Option.bind_eq_some_iff.mpr ⟨z,ok,?_⟩
        obtain ⟨z,ok,done⟩ := Option.bind_eq_some_iff.mp done
        obtain ⟨v,body,next⟩ := Option.bind_eq_some_iff.mp done
        exact Option.bind_eq_some_iff.mpr ⟨z,ok,Option.bind_eq_some_iff.mpr
          ⟨v,exec_mono budget body,ih (Nat.le_of_succ_le_succ ticks) next⟩⟩

theorem run_mono (budget : n ≤ m) (ticks : d ≤ k) (done : run f n d code s = some t) :
    run f m k code s = some t := by
  induction code generalizing s with
  | nil => exact done
  | cons a rest ih =>
    rw [run] at done ⊢
    obtain ⟨u,first,last⟩ := Option.bind_eq_some_iff.mp done
    refine Option.bind_eq_some_iff.mpr ⟨u,?_,ih last⟩
    cases a with
    | straight a => exact exec_mono budget (ss := [a]) first
    | cycle w => exact iterate_mono budget ticks (w := w) first

def Runs (f : Schema.Func) (b : Body) (code : List Segment) (args : List Int)
    (t : State) (v : Int) : Prop :=
  (∃ n d, run f n d code (initial args) = some t) ∧ eval t none b.result = some v

theorem deterministic {u : State} {x y : Int}
    (left : Runs f b code args t x) (right : Runs f b code args u y) : t = u ∧ x = y := by
  obtain ⟨⟨n,d,l⟩,a⟩ := left
  obtain ⟨⟨m,k,r⟩,c⟩ := right
  have one := run_mono (Nat.le_max_left n m) (Nat.le_max_left d k) l
  have two := run_mono (Nat.le_max_right n m) (Nat.le_max_right d k) r
  cases Option.some.inj (one.symm.trans two)
  exact ⟨rfl,Option.some.inj (a.symm.trans c)⟩

theorem outcome (correct : Correct f n) (read : body f = some b)
    (parsed : b.stmts.mapM (parse f) = some code) (adm : Admitted f b args) :
    ∃ t x, b.ret.fits x ∧ TrueAt t (some x) b.post ∧ Frame f t ∧ Preserves f (initial args) t ∧
      ∀ u y, Runs f b code args u y ↔ u = t ∧ y = x := by
  obtain ⟨_,_,dec,prog,ok⟩ := correct
  cases Option.some.inj (read.symm.trans dec)
  cases Option.some.inj (parsed.symm.trans prog)
  obtain ⟨t,x,d,all⟩ := ok args adm
  obtain ⟨run,ret,range,post,frame,keep⟩ := all n d (Nat.le_refl _) (Nat.le_refl _)
  have first : Runs f b code args t x := ⟨⟨_,_,run⟩,ret⟩
  refine ⟨t,x,range,post,frame,keep,fun u y => ⟨fun reached => deterministic reached first,?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact first

theorem semantic {bytes : CoreBytes.Bytes} {ds q : Schema.Program} {inv : Inventory} {i : Nat}
    (read : CoreBytes.Projected bytes Schema.decode ds)
    (ok : accepts ds n inv = true) (valid : Valid inv.goals)
    (observed : CoreBytes.Projected bytes Schema.decode q)
    (index : 5 ≤ i) (nonentry : q.entry ≠ some i) (pos : q.fns[i]? = some f)
    (seen : body f = some b) (parsed : b.stmts.mapM (parse f) = some code)
    (adm : Admitted f b args) :
    ∃ t x, b.ret.fits x ∧ TrueAt t (some x) b.post ∧ Frame f t ∧ Preserves f (initial args) t ∧
      ∀ u y, Runs f b code args u y ↔ u = t ∧ y = x := by
  have h := (from_bytes read ok valid q observed).2 i f pos
  rw [if_neg (Nat.not_lt.mpr index),if_neg (fun e => nonentry (beq_iff_eq.mp e))] at h
  exact outcome h.2 seen parsed adm

#print axioms semantic
end Makoto.S1.CoreVC.Loop
