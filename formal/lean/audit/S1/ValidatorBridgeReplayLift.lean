import ValidatorBridgeReplaySource

/-! Widening a host selection can admit a previously rejected direct
    call. A successful walk already had permission at each such call,
    so widening retains its states and every logged exit unchanged. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Replay
open Schema Raw Raw.Full Static Interprocedural
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Widen
open Nested HostLive
variable {α β : Type} {p : Schema.Program} {f : Func} {a b : Action}
    {d n : Nat} {code : Block} {s : St} {k : StmtKind} {ids more : List Nat}

def Straight : StmtKind → Prop
  | .If .. | .Switch .. | .While .. => False
  | _ => True

def Extends (a b : Action) :=
  ∀ k, Straight k → ∀ s x, a k s = some x → b k s = some x

theorem direct (inc : ids ⊆ more) :
    Extends ((rule (.host ids)).action p f) ((rule (.host more)).action p f) := by
  intro k leaf s x ok
  change StaticFlow.action p f ids.contains k s = some x at ok
  change StaticFlow.action p f more.contains k s = some x
  cases k <;> first | contradiction | exact ok | skip
  case Return t => cases t <;> exact ok
  case Call dst g args ghosts =>
    cases g with
    | Fn i =>
      rw [StaticFlow.action] at ok ⊢
      cases allowed : ids.contains i
      · simp only [allowed] at ok
        split at ok
        · simp_all
        split at ok
        · simp_all
        simp [Option.bind_eq_some_iff,guarded] at ok
      have still : more.contains i = true := List.contains_iff_mem.mpr (inc (List.contains_iff_mem.mp allowed))
      simpa only [allowed,still] using ok

theorem marks (inc : ids ⊆ more) :
    Extends (marked p f (rule (.host ids))) (marked p f (rule (.host more))) := by
  intro k leaf s x ok
  obtain ⟨y,u,v⟩ := Option.map_eq_some_iff.mp ok
  exact Option.map_eq_some_iff.mpr ⟨y,direct inc k leaf s y u,v⟩

def Keeps (x y : Log α) : Prop := ∀ z, x.run = some z → y.run = some z
theorem same (x : Log α) : Keeps x x := fun _ ok => ok

theorem bind {x y : Log α} {k l : α → Log β} (one : Keeps x y) (two : ∀ t, Keeps (k t) (l t)) :
    Keeps (x >>= k) (y >>= l) := by
  rintro ⟨z,zs⟩ ok
  obtain ⟨t,us,vs,u,v,rfl⟩ := step.mp ok
  exact step.mpr ⟨t,us,vs,one _ u,two t _ v,rfl⟩

theorem repeatStep {x y : St → Log Round} (keep : ∀ t, Keeps (x t) (y t)) :
    Keeps (rounds x n s) (rounds y n s) := by
  induction n generalizing s with
  | zero => exact same _
  | succ n ih =>
    rintro ⟨r,rs⟩ ok
    simp only [rounds,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok ⊢
    obtain ⟨v,ys,run,u,fold,done⟩ := ok
    refine ⟨v,ys,keep _ _ run,u,fold,?_⟩
    split at done
    · simp only [*,if_true]
    exact (if_neg (by assumption)).trans (ih _ done)

theorem arms {c e : Trace} (keep : ∀ b t, Keeps (c b t) (e b t))
    (m : Bool) (ty : Schema.Ty) (xs : List SwitchArm) :
    Keeps (branches p f c m ty s xs) (branches p f e m ty s xs) := by
  induction xs with
  | nil => exact same _
  | cons arm rest ih =>
    rw [branches,branches]
    exact bind (same _) fun u => bind (keep _ u) fun _ => bind ih fun _ => same _

theorem one {c e : Trace} (ext : Extends a b) (keep : ∀ block t, Keeps (c block t) (e block t))
    (k : StmtKind) : Keeps (Nested.inspect p f a c k s) (Nested.inspect p f b e k s) := by
  have atom (j : StmtKind) (leaf : Straight j) :
      Keeps (Nested.lift (a j s)) (Nested.lift (b j s)) := by
    intro z ok
    obtain ⟨x,test,eq⟩ := Option.map_eq_some_iff.mp ok
    exact Option.map_eq_some_iff.mpr ⟨x,ext j leaf s _ test,eq⟩
  cases k <;> first | exact atom _ True.intro | skip
  case If =>
    rw [Nested.inspect,Nested.inspect]
    exact bind (same _) fun ⟨_,u⟩ => bind (same _) fun _ =>
      bind (keep _ u) fun _ => bind (keep _ u) fun _ => bind (same _) fun _ => same _
  case Switch =>
    simp only [Nested.inspect]
    exact bind (same _) fun ⟨_,_⟩ => bind (same _) fun _ =>
      bind (arms keep _ _ _) fun _ => bind (same _) fun _ => same _
  case While =>
    rw [Nested.inspect,Nested.inspect]
    refine bind (repeatStep ?_) fun _ => bind (same _) fun _ => same _
    intro t
    rw [pass,pass]
    refine bind (keep _ t) fun v => bind (same _) fun _ => ?_
    cases v.next
    · exact same _
    exact bind (same _) fun ⟨_,u⟩ => bind (same _) fun _ => bind (keep _ u) fun _ => same _

theorem walk (ext : Extends a b) :
    Keeps (trace p f a n d code s) (trace p f b n d code s) := by
  induction n generalizing d code s with
  | zero => exact same _
  | succ n ih =>
    cases code with
    | nil => exact same _
    | cons stmt tail =>
      obtain ⟨k,site,span⟩ := stmt
      rw [trace,trace]
      refine bind (same _) fun _ => bind (one ext (fun b t => ih (d := d+1) (code := b) (s := t)) k) fun v =>
        bind (same _) fun _ => ?_
      cases v.next
      · exact same _
      exact bind ih fun _ => same _

theorem review {v : Flow.Init} {es : List Event}
    (inc : ids ⊆ more)
    (ok : Nested.review p f ((rule (.host ids)).action p f)
      (marked p f (rule (.host ids))) n code = some (v,es)) :
    Nested.review p f ((rule (.host more)).action p f)
      (marked p f (rule (.host more))) n code = some (v,es) := by
  obtain ⟨_,_,xs,ys,raw,shadow,_⟩ := Nested.ordered (Nested.reviewed.mp ok).1
  have raw' := walk (direct inc) _ raw
  have shadow' := walk (marks inc) _ shadow
  simp only [Nested.review,raw,shadow] at ok
  simp only [Nested.review,raw',shadow']
  exact ok

theorem frame {i : Nat} {x : Frame} (inc : ids ⊆ more)
    (ok : examine p n (.host ids) i = some x) :
    examine p n (.host more) i = some x := by
  simp only [examine,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def] at ok ⊢
  obtain ⟨f,find,z,yes,body,decl,v,es,pass,eq⟩ := ok
  exact ⟨f,find,z,yes,body,decl,v,es,review inc pass,eq⟩

#print axioms direct
#print axioms marks
#print axioms walk
#print axioms review
#print axioms frame
end Widen
end Makoto.S1.ValidatorBridge.Flow.Joins.Replay
