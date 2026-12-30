import ValidatorBridgeJoinDepth

/-! Statement order follows from the instrumented walk itself. A
    successful call at a greater depth never emits a sibling of
    the calling statement, even when loop inference retries. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Nested
open Schema Raw Raw.Full Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {α β : Type} {p : Schema.Program} {f : Func} {a : Action}
    {d n : Nat} {code : Block} {s : St} {out : Out} {xs : List Row}

theorem step {x : Log α} {k : α → Log β} {b : β} :
    (x >>= k).run = some (b,xs) ↔
      ∃ y us vs, x.run = some (y,us) ∧ (k y).run = some (b,vs) ∧ xs = us ++ vs := by
  change (do
    let (a,us) ← x.run
    let (r,vs) ← (k a).run
    return (r,us ++ vs) : Option (β × List Row)) = some (b,xs) ↔ _
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨y,us,u,_,vs,v,rfl,rfl⟩
    exact ⟨y,us,vs,u,v,rfl⟩
  rintro ⟨y,us,vs,u,v,rfl⟩
  exact ⟨y,us,u,b,vs,v,rfl,rfl⟩

def Inside (d : Nat) (x : Log α) :=
  ∀ y rs, x.run = some (y,rs) → ∀ r ∈ rs, d ≤ r.1

theorem linked {x : Log α} {k : α → Log β} (one : Inside d x)
    (two : ∀ y, Inside d (k y)) : Inside d (x >>= k) := by
  intro z zs ok r mem
  obtain ⟨y,us,vs,u,v,rfl⟩ := step.mp ok
  exact (List.mem_append.mp mem).elim (one y us u r) (two y z vs v r)

theorem silent (x : Option α) : Inside d (lift x) := by
  intro y ys ok
  cases x <;> cases ok
  simp

theorem empty (x : α) : Inside d (pure x) := by
  intro y ys ok
  cases ok
  simp

theorem loops {step : St → Log Round} (h : ∀ t, Inside d (step t)) :
    Inside d (rounds step n s) := by
  induction n generalizing s with
  | zero => exact silent _
  | succ n ih =>
    intro r rs ok
    simp only [rounds,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨v,ys,run,u,_,done⟩ := ok
    split at done
    · cases done
      exact h s _ _ run
    exact ih (s := u) r rs done

theorem armsInside {c : Trace} (h : ∀ b t, Inside d (c b t)) (m : Bool) (ty : Schema.Ty)
    (arms : List SwitchArm) : Inside d (branches p f c m ty s arms) := by
  induction arms with
  | nil => exact empty _
  | cons arm rest ih =>
    rw [branches]
    exact linked (silent _) fun u => linked (h arm.body u) fun _ => linked ih fun _ => empty _

theorem inspectInside {c : Trace} (h : ∀ b t, Inside d (c b t)) (k : StmtKind) :
    Inside d (inspect p f a c k s) := by
  cases k <;> first | exact silent _ | skip
  case If =>
    rw [inspect]
    exact linked (silent _) fun ⟨_,u⟩ => linked (silent _) fun _ =>
      linked (h _ u) fun _ => linked (h _ u) fun _ => linked (silent _) fun _ => empty _
  case Switch =>
    simp only [inspect]
    exact linked (silent _) fun ⟨_,_⟩ => linked (silent _) fun _ =>
      linked (armsInside h _ _ _) fun _ => linked (silent _) fun _ => empty _
  case While =>
    rw [inspect]
    refine linked (loops ?_) fun _ => linked (silent _) fun _ => empty _
    intro t
    rw [pass]
    refine linked (h _ t) fun v => linked (silent _) fun _ => ?_
    cases v.next
    · exact empty _
    exact linked (silent _) fun ⟨_,u⟩ => linked (silent _) fun _ =>
      linked (h _ u) fun _ => empty _

theorem below {x : Log α} (h : Inside (d+1) x) : Inside d x :=
  fun y rows ok r mem => Nat.le_of_succ_le (h y rows ok r mem)

theorem deeper : Inside d (trace p f a n d code s) := by
  induction n generalizing d code s with
  | zero => exact silent _
  | succ n ih =>
    cases code with
    | nil => exact empty _
    | cons stmt tail =>
      obtain ⟨k,site,span⟩ := stmt
      rw [trace]
      refine linked (silent _) fun _ => linked (inspectInside (fun b u => below (ih (d := d+1) (code := b) (s := u))) _) fun v =>
        linked ?_ fun _ => ?_
      · intro x ys ok
        cases ok
        simp
      cases v.next
      · exact linked (silent _) fun _ => empty _
      exact linked ih fun _ => empty _

def level (d : Nat) (rs : List Row) := rs.filter fun r => r.1 == d

theorem hidden {x : Log α} {y : α} (h : Inside (d+1) x) (ok : x.run = some (y,xs)) :
    level d xs = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r mem
  simpa using Nat.ne_of_gt (h _ _ ok r mem)

/-- At its own depth, the complete walk reproduces the original outer
    trace with exactly one event per source statement in source order. -/
theorem aligned (ok : (trace p f a n d code s).run = some (out,xs)) :
    (level d xs).map (·.2.1) = code.map (·.site) ∧
    Observation.traceWith (route p f a) n code s = some (out,(level d xs).map exitRow) := by
  induction n generalizing code s out xs with
  | zero => contradiction
  | succ n ih =>
    cases code with
    | nil => cases ok; exact ⟨rfl,rfl⟩
    | cons stmt tail =>
      obtain ⟨k,site,span⟩ := stmt
      rw [trace] at ok
      obtain ⟨_,us,rest,beginAt,after,rfl⟩ := step.mp ok
      obtain ⟨v,vs,more,branch,finish,rfl⟩ := step.mp after
      obtain ⟨_,ws,last,logAt,restAt,rfl⟩ := step.mp finish
      have base := hidden (d := d) (inspectInside (fun _ _ => deeper) _) branch
      have root : route p f a (scanWith (route p f a) n) k s = some v := by
        have first := congrArg (Option.map Prod.fst) branch
        change erase _ = some v at first
        rw [inspected,projected] at first
        simp only [lift,Option.map_eq_some_iff,Prod.mk.injEq] at beginAt
        obtain ⟨_,yes,_,_⟩ := beginAt
        simp only [route,yes,Option.bind_eq_bind,Option.bind_some,first]
      cases logAt
      simp only [lift,Option.map_eq_some_iff,Prod.mk.injEq] at beginAt
      obtain ⟨_,_,_,rfl⟩ := beginAt
      simp only [level] at base
      simp only [level,List.filter_append,List.filter_cons,beq_self_eq_true,if_true,base,
        List.nil_append,List.map_cons,List.cons_append,
        Observation.traceWith,root,Option.bind_eq_bind,Option.bind_some]
      cases next : v.next with
      | none =>
        simp only [next] at restAt
        obtain ⟨_,ys,zs,valid,final,rfl⟩ := step.mp restAt
        simp only [lift,Option.map_eq_some_iff,Prod.mk.injEq,guarded,List.isEmpty_iff] at valid
        obtain ⟨_,rfl,_,rfl⟩ := valid
        cases final
        exact ⟨rfl,by simp [exitRow,guard]⟩
      | some u =>
        simp only [next] at restAt
        obtain ⟨z,ys,zs,run,final,rfl⟩ := step.mp restAt
        cases final
        obtain ⟨sites,earlier⟩ := ih run
        simp only [level] at sites earlier
        simp [earlier,sites,exitRow]

#print axioms deeper
#print axioms aligned
end Makoto.S1.ValidatorBridge.Flow.Joins.Nested
