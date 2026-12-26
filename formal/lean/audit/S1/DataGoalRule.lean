import DataGoalReturn
import DataCallPlaces

/-! Rules for call arguments without extra proof obligations. These cover values,
    place loans that need no comparison of indices, constant byte slices and fresh byte workspaces. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false

variable {one two : Calls.Rule}

/-- The second rule where the first refuses. -/
def otherwise (one two : Calls.Rule) : Calls.Rule := fun p f st g args =>
  match one p f st g args with
  | some u => some u
  | none => two p f st g args

theorem otherwiseCases {p : Program} {f g : Func} {st u : Static.St} {args : List Arg} (ok : otherwise one two p f st g args = some u) :
    one p f st g args = some u ∨ two p f st g args = some u := by
  unfold otherwise at ok
  split at ok
  · rename_i eq; cases ok; exact .inl eq
  · exact .inr ok

theorem otherwiseLend (first : Lawful one) (second : Lawful two) : Lawful (otherwise one two) where
  asks nat ok need := (otherwiseCases ok).elim (fun ok => first.asks nat ok need) fun ok => second.asks nat ok need
  ok ty own models sig ok far need := (otherwiseCases ok).elim (fun ok => first.ok ty own models sig ok far need)
    fun ok => second.ok ty own models sig ok far need

/-! Workspaces. Each exclusive argument in this rule is fresh. The ordinary
   rule still handles place loans separately. A constant slice occupies a
    shared parameter slot but has no origin in the caller's mutable store. -/
section
open Static
variable {p : Program} {f g : Func} {st u : St} {s t : Store} {k : Nat} {args : List Arg}

def workArg (p : Program) (f g : Func) (ty : Ty) (st : St) : ParamMode → Arg → Option St
  | .Value,.Value o => do
    let (a,u) ← Static.operand p f st o
    guard (a = ty)
    return u
  | .Ref,.Const i => do
    let xs ← Constant.bytes p i
    guard (ty = .Slice (.Int .U8) ∧ xs.length ≤ most p (.Int .U8))
    return st
  | .RefMut,.Scratch n => do
    guard (scratchOK p f g ty n)
    return st
  | _,_ => none

def workArgs (p : Program) (f g : Func) : St → Nat → List Param → List Arg → Option St
  | st,_,[],[] => some st
  | st,k,q::qs,a::as => do
    let d ← g.locals[k]?
    let u ← workArg p f g d.ty st q.mode a
    workArgs p f g u (k+1) qs as
  | _,_,_,_ => none

def workspaces : Calls.Rule := fun p f st g args => do
  guard (g.body.isSome && args.any fun | .Scratch _ | .Const _ => true | _ => false)
  workArgs p f g st 0 g.params args

def LocalWork (g : Func) (back : Calls.Targets) : Prop :=
  ∀ j q, (j,q) ∈ back → q = none ∧ ∃ d, g.locals[j]? = some d ∧ d.ty = .Slice (.Int .U8)

def constViews (k : Nat) (qs : List Param) : Calls.Loans :=
  (Calls.params .Ref k qs).map fun j => (j,none)

theorem workGiven {d : LocalDecl} {m : ParamMode} {a : Arg} (models : Static.Models p f st s)
    (decl : g.locals[k]? = some d) (ok : workArg p f g d.ty st m a = some u) :
    ∃ v back t, Calls.pass p (Calls.elems p g k) s k m a = some (v,(if m = .Ref then [(k,none)] else []),back,t) ∧ Static.Models p f u t ∧
      Has p false d.ty v ∧ back.map (·.1) = (if m = .RefMut then [k] else []) ∧ LocalWork g back := by
  cases m <;> cases a <;> simp only [workArg,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.exists,reduceCtorEq] at ok
  case Value.Value =>
    obtain ⟨_,_,read,_,rfl,rfl⟩ := ok
    obtain ⟨v,t,read,ty,models⟩ := operandOk models read
    exact ⟨v,[],t,by simp [Calls.pass,read],models,ty,rfl,by simp [LocalWork]⟩
  case Ref.Const i =>
    obtain ⟨xs,read,_,⟨ty,_⟩,rfl⟩ := ok
    refine ⟨Constant.value xs,[],s,?_,models,?_,rfl,by simp [LocalWork]⟩
    · simp [Calls.pass,Calls.elems,decl,ty,Calls.slices,guard,read]
    · rw [ty]
      exact Constant.typed read
  case RefMut.Scratch n =>
    obtain ⟨_,allowed,rfl⟩ := ok
    obtain ⟨ty,size,len,_⟩ := (show _ from of_decide_eq_true allowed)
    refine ⟨Calls.scratchBytes n,[(k,none)],s,?_,models,?_,rfl,?_⟩
    · simp [Calls.pass,size,Calls.elems,decl,ty,Calls.slices,guard]
    · rw [ty]
      refine .slice (by simpa using Nat.lt_of_le_of_lt len mostFits) fun x inside => ?_
      rw [List.eq_of_mem_replicate inside]
      exact .number (by decide)
    · intro j q here
      simp only [List.mem_singleton,Prod.mk.injEq] at here
      obtain ⟨rfl,rfl⟩ := here
      exact ⟨rfl,d,decl,ty⟩

theorem workLent {qs : List Param} (models : Static.Models p f st s)
    (ok : workArgs p f g st k qs args = some u) :
    ∃ vs back t, Calls.lend p (Calls.elems p g) s k qs args = some (vs,constViews k qs,back,t) ∧ Static.Models p f u t ∧
      back.map (·.1) = Calls.params .RefMut k qs ∧ LocalWork g back ∧
      ∀ (i : Nat) v d, vs[i]? = some v → g.locals[k+i]? = some d → Has p false d.ty v := by
  induction qs generalizing st s k args with
  | nil =>
    cases args <;> simp only [workArgs,Option.some.injEq,reduceCtorEq] at ok
    subst ok
    exact ⟨[],[],s,rfl,models,rfl,by simp [LocalWork],by simp⟩
  | cons q qs ih =>
    cases args with
    | nil => simp [workArgs] at ok
    | cons a args =>
      simp only [workArgs,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨d,decl,z,one,rest⟩ := ok
      obtain ⟨v,x,t,first,models,good,keys,local1⟩ := workGiven models decl one
      obtain ⟨vs,xs,w,more,models,keys',local2,types⟩ := ih models rest
      refine ⟨v::vs,x++xs,w,?_,models,?_,?_,?_⟩
      · simp only [Calls.lend,first,more,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        unfold constViews
        rw [Calls.params]
        split <;> rfl
      · simp only [List.map_append,keys,keys',Calls.params]
        split <;> rfl
      · intro j q here
        exact (List.mem_append.mp here).elim (local1 j q) (local2 j q)
      · intro i v' d' here found
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at here
          rw [Nat.add_zero,decl] at found
          cases found; cases here; exact good
        | succ i => exact types i v' d' here (by rw [show k+1+i = k+(i+1) by omega]; exact found)

/-- The complete final byte slices own no heap objects. Dropping them leaves
    the caller's store exactly as it stood after evaluating the arguments. -/
theorem workRestored {L : Nat → Nat} {back : Calls.Targets} {outs : List (Option Place × Value)}
    {views : List Nat} (local' : LocalWork g back) (given : Calls.Returns p g L back outs) :
    Calls.restore views outs t = some t := by
  induction back generalizing outs with
  | nil =>
    have : outs = [] := by simpa using given.1
    rw [this]; rfl
  | cons x back ih =>
    obtain ⟨j,q⟩ := x
    obtain ⟨rfl,d,decl,ty⟩ := local' j q (by simp)
    obtain ⟨keys,fine⟩ := given
    cases outs with
    | nil => simp at keys
    | cons o outs =>
      obtain ⟨q,v⟩ := o
      simp only [List.map_cons,List.cons.injEq] at keys
      obtain ⟨rfl,keys⟩ := keys
      have good := (fine 0 j none v d rfl rfl decl).1
      rw [ty] at good
      have empty := freeOwners (copy := false) (n := 2) (by rfl) good
      have next := ih (fun j q i => local' j q (.tail _ i))
        (outs := outs) ⟨keys,fun i k q x d here there decl => fine (i+1) k q x d here there decl⟩
      simp [Calls.restore,empty,guard,next]

theorem workspacesLend : Lawful workspaces where
  asks := by
    intro p f g st u s args nat ok _
    obtain ⟨op,_,is,_⟩ := Calls.nativeParts nat
    simp [workspaces,Option.bind_eq_some_iff,Static.guarded,Calls.opBody is] at ok
  ok := by
    intro p f g st u s args ty _ models _ ok _ _
    simp only [workspaces,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ok⟩ := ok
    obtain ⟨vs,back,t,given,models,keys,local',types⟩ := workLent models ok
    exact ⟨vs,constViews 0 g.params,back,t,given,by simp [Calls.steady,constViews],
      by simp [constViews,Calls.viewsOf,Function.comp_def],keys,
      fun i v d here decl => types i v d here (by simpa using decl),
      Static.shaped ty models,fun _ returns => ⟨t,workRestored local' returns,models,fun _ _ _ _ => .refl⟩⟩

end

def handed : Calls.Rule := otherwise Calls.values (otherwise Calls.sure workspaces)

theorem handedLend : Lawful handed := otherwiseLend Calls.valuesLend (otherwiseLend Calls.sureLend workspacesLend)

#print axioms handedLend
end Makoto.S1.Raw.Full.Goal
