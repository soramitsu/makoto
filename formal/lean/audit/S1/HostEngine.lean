import HostStep
import DataCallRun

/-! Extend the ordinary call engine by a stream of host choices.
    Each choice supplies a contract-admitted answer to the current request.
    A later choice is independent, with the same observation function.
    This models completed calls. It assumes no fairness or response time.
    Only the host operation changes the stream or the host effect history.
    Control, bounds, ownership and return checks use the existing driver. -/
namespace Makoto.S1.HostLive.Machine
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Obs := Host.Observe Inputs
abbrev Choice (obs : Obs) := ∀ a : Site, {r : Host.Reply // Host.Admitted obs a.call a.initial r}
abbrev Tape (obs : Obs) := Nat → Choice obs

variable {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w u : Effects.World} {t : Store}

def tail (rs : Tape obs) : Tape obs := fun n => rs (n+1)

/-- Any particular admitted completion can occur, followed by any tape.
    Choice is used in this existence proof only, for requests not made. -/
theorem extend {r : Host.Reply} (ok : Host.Admitted obs a.call a.initial r) (rs : Tape obs) :
    ∃ tape : Tape obs, (tape 0 a).val = r ∧ tail tape = rs := by
  classical
  let first : Choice obs := fun site =>
    if h : Host.Admitted obs site.call site.initial r then ⟨r,h⟩
    else ⟨_,(Host.permitted obs site.call site.initial).choose_spec⟩
  exact ⟨fun n => match n with | 0 => first | i+1 => rs i,by simp [first,ok],rfl⟩

theorem possible (obs : Obs) : Nonempty (Tape obs) :=
  ⟨fun _ a => ⟨_,(Host.permitted obs a.call a.initial).choose_spec⟩⟩

structure Memory (obs : Obs) where
  calls : Calls.State
  world : Effects.World
  tape : Tape obs

abbrev Change (obs : Obs) := Reply (Memory obs) Raw.Full.Value

/-- A marked host intrinsic cannot fall through to an ordinary body,
    including when the declaration or the supplied operands are malformed. -/
def marked (p : Schema.Program) : StmtKind → Bool
  | .Call _ (.Fn i) _ _ =>
    match p.fns[i]?.bind (·.intrinsic) with
    | some (.Host _) => true
    | _ => false
  | _ => false

def writable (m : Calls.State) (a : Site) : Bool :=
  m.live.views.all fun i => i != a.dst && some i != a.slot

/-- Use the active function's permissions, even inside a nested call. -/
def check (p : Schema.Program) (m : Calls.State) (k : StmtKind) : Option (Func × Site) := do
  let g ← p.fns[m.live.fid]?
  let a ← prepare p g m.live.store k
  guard (writable m a)
  return (g,a)

def put (m : Calls.State) (t : Store) : Calls.State :=
  {m with live := {m.live with store := t}}

def ordinary (s : Memory obs) : Except Raw.Full.Fault Calls.Change → Except Raw.Full.Fault (Change obs)
  | .error err => .error err
  | .ok d => .ok ⟨{s with calls := d.data},d.advice,d.result⟩

def perform (p : Schema.Program) (s : Memory obs) (k : StmtKind) : Except Raw.Full.Fault (Change obs) :=
  if marked p k then
    match check p s.calls k with
    | none => .error .invalid
    | some (g,a) =>
      match HostLive.step p g k obs s.calls.live.store s.world (s.tape 0 a).val with
      | none => .error .invalid
      | some (out,u) => .ok {data := ⟨put s.calls out,u,tail s.tape⟩}
  else ordinary s (Calls.perform p s.calls k)

def engine (obs : Obs) : Engine (Memory obs) Raw.Full.Value Raw.Full.Fault where
  perform p _ := perform p
  branch s c := ordinary s (Calls.branch s.calls c)
  shape p _ s := Calls.shape p s.calls
  finish p _ s := Calls.finish p s.calls
  owned s := Calls.engine.owned s.calls
  gone s := Calls.engine.gone s.calls
  held := Calls.engine.held
  invalid := .invalid
  limit := .limit
  stuck := .trapped

theorem checked (ok : check p m k = some (g,a)) :
    p.fns[m.live.fid]? = some g ∧ prepare p g m.live.store k = some a ∧ writable m a = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,idx,y,prep,_,clear,rfl,rfl⟩ := ok
  exact ⟨idx,prep,clear⟩

theorem called (ok : check p m k = some (g,a)) :
    marked p k = true ∧ ∃ args, k = .Call (some a.dst) (.Fn a.callee) args [] ∧
      ∃ decl, p.fns[a.callee]? = some decl ∧ decl.body = none := by
  have ready := prepared (checked ok).2.1
  obtain ⟨args,rfl,_⟩ := ready.arguments
  obtain ⟨decl,idx,sig,_⟩ := ready.signature
  obtain ⟨tag,body⟩ := HostSignatures.bodyless sig
  exact ⟨by simp [marked,idx,tag],args,rfl,decl,idx,body⟩

theorem admitted (ok : check p m k = some (g,a)) (rs : Tape obs) (w : Effects.World) :
    ∃ t u, HostLive.step p g k obs m.live.store w (rs 0 a).val = some (t,u) := by
  exact ⟨_,_,(completed (checked ok).2.1).mpr ⟨(rs 0 a).property,rfl,rfl⟩⟩

theorem host (ok : check p m k = some (g,a)) {rs : Tape obs}
    (done : HostLive.step p g k obs m.live.store w (rs 0 a).val = some (t,u)) :
    perform p ⟨m,w,rs⟩ k = .ok {data := ⟨put m t,u,tail rs⟩} := by
  simp only [perform,(called ok).1,ite_true,ok,done]

theorem protectedViews (clear : writable m a = true) (i : Nat) (view : i ∈ m.live.views) :
    i ≠ a.dst ∧ a.slot ≠ some i := by
  have h := List.all_eq_true.mp clear i view
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨h.1,Ne.symm h.2⟩

theorem hostShape (ok : check p m k = some (g,a)) {r : Host.Reply}
    (done : HostLive.step p g k obs m.live.store w r = some (t,u))
    (typed : Calls.shape p m = true) : Calls.shape p (put m t) = true := by
  obtain ⟨idx,prep,_⟩ := checked ok
  simp only [Calls.shape,Calls.State.acts,put,List.all_cons,idx,Bool.and_eq_true] at typed ⊢
  exact ⟨(safe prep done).typed typed.1,typed.2⟩

theorem keptHost (ok : check p m k = some (g,a)) {r : Host.Reply}
    (done : HostLive.step p g k obs m.live.store w r = some (t,u)) :
    Kept Calls.engine m {data := put m t} := by
  obtain ⟨_,prep,clear⟩ := checked ok
  have wrote := (safe prep done).store
  exact Calls.keptLive wrote.length
    (fun i view => wrote.other i (protectedViews clear i view).1 (protectedViews clear i view).2)
    (fun i => by simp [emitted,wrote.inventory]) (by rw [wrote.retired]; exact List.suffix_refl _)

private theorem liftKept {s : Memory obs} {d : Calls.Change} (kept : Kept Calls.engine s.calls d) :
    Kept (engine obs) s ⟨{s with calls := d.data},d.advice,d.result⟩ := by
  refine ⟨fun i => ?_,kept.2⟩
  have eq : emitted (engine obs) d.result = emitted Calls.engine d.result := by cases d.result <;> rfl
  rw [eq]
  exact kept.1 i

private theorem performed {s : Memory obs} {d : Change obs} (ok : perform p s k = .ok d) :
    Kept (engine obs) s d ∧ Listed d k := by
  unfold perform at ok
  split at ok
  · cases ready : check p s.calls k with
    | none => rw [ready] at ok; contradiction
    | some pair =>
      obtain ⟨g,a⟩ := pair
      obtain ⟨t,u,done⟩ := admitted ready s.tape s.world
      rw [ready] at ok
      simp only [done,Except.ok.injEq] at ok
      subst d
      obtain ⟨_,args,rfl,_⟩ := called ready
      have kept := keptHost ready done
      exact ⟨⟨fun i => kept.1 i,kept.2⟩,false,rfl⟩
  · cases act : Calls.perform p s.calls k with
    | error e => rw [act] at ok; contradiction
    | ok result =>
      rw [act] at ok
      cases ok
      obtain ⟨kept,listed⟩ := Calls.performed act
      refine ⟨liftKept kept,?_⟩
      unfold Listed at listed ⊢
      split at listed <;> assumption

/-- The original conservation theorem now applies to mixed executions,
    including shared parameters of saved callers and every host write. -/
theorem lawful (obs : Obs) : Lawful (engine obs) where
  keeps _ _ _ _ _ ok := (performed ok).1
  lists _ _ _ _ _ ok := (performed ok).2
  tests s c d ok := by
    change ordinary s (Calls.branch s.calls c) = .ok d at ok
    cases act : Calls.branch s.calls c with
    | error e => rw [act] at ok; contradiction
    | ok result =>
      rw [act] at ok
      cases ok
      obtain ⟨kept,advice⟩ := Calls.lawful.tests s.calls c result act
      exact ⟨liftKept kept,advice⟩

theorem correct {C : Type} {cur : Raw.Cursor C} {b : Raw.Budget} {n : Nat}
    {c : Raw.Config C} {s : Memory obs} {out : Answer C (Memory obs) Raw.Full.Value}
    (distinct : (Calls.engine.books s.calls).Nodup)
    (ok : drive cur (engine obs) p f b n c s = .success out) :
    Raw.Full.Correct cur (engine obs) p f b c s out :=
  Raw.Full.correct (lawful obs) distinct ok

#print axioms possible
#print axioms extend
#print axioms hostShape
#print axioms lawful
#print axioms correct
end Makoto.S1.HostLive.Machine
