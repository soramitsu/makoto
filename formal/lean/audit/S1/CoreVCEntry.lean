import CoreVCNativeIdentity

/-! A direct, scalar main program can call procedures whose termination
and postconditions were established by the existing receipt checker.
Entry is checked separately. Its body can contain no hidden proof sites. -/
namespace Makoto.S1.CoreVC.Native.Entry
open Bridge
set_option autoImplicit false
set_option maxHeartbeats 3000000

inductive Command where
  | call (dst target : Nat) (args : List Schema.Arg)
  | copy (dst src : Nat)
  | finish

def command (s : Schema.Stmt) : Option Command :=
  match s.kind with
  | .Call (some dst) (.Fn target) args [] => some (.call dst target args)
  | .Let dst (.Use (.Copy src)) => some (.copy dst src)
  | .Return none => some .finish
  | _ => none

def program (f : Schema.Func) : Option (List Command) := do
  let ss ← f.body
  guard (sourceSites ss = List.range ss.length)
  ss.mapM command

/-- An execution records each call's concrete argument vector, returned
frame and value. There is no contract check in the entry semantics. -/
structure Event where
  target : Nat
  args : List Int
  frame : State
  value : Int

inductive Runs (p : Schema.Program) (f : Schema.Func) :
    List Command → State → State → List Event → Prop where
  | finish (s) : Runs p f [.finish] s s []
  | copy {s t ds a i x trace} (read : s i = some x)
      (next : Runs p f ds (Bridge.set s a x) t trace) :
      Runs p f (.copy a i :: ds) s t trace
  | call {s t ds a i args vs g b u x trace}
      (atFn : p.fns[i]? = some g) (read : body g = some b)
      (inputs : Calls.readArgs f s args = some vs) (done : Auto.Runs p i g b vs u x)
      (next : Runs p f ds (Bridge.set s a x) t trace) :
      Runs p f (.call a i args :: ds) s t (⟨i,vs,u,x⟩ :: trace)

def Answered (p : Schema.Program) (e : Event) : Prop :=
  ∃ g b, p.fns[e.target]? = some g ∧ body g = some b ∧
    Admitted g b e.args ∧ Calls.Answer g b e.args e.frame e.value

def Complete (p : Schema.Program) (f : Schema.Func) (ds : List Command) (s : State) : Prop :=
  ∃ t trace, Frame f t ∧ (∀ c ∈ trace, Answered p c) ∧
    ∀ v ys, Runs p f ds s v ys ↔ v = t ∧ ys = trace

def Live (ids : List Nat) (s : State) := ∀ i ∈ ids, ∃ x, s i = some x

private theorem live_set {s : State} {ids : List Nat} {i : Nat} {v : Int} (live : Live ids s) :
    Live (i :: ids) (Bridge.set s i v) := by
  intro j h
  by_cases e : j = i
  · subst j
    exact ⟨v,by simp [Bridge.set]⟩
  · obtain ⟨x,r⟩ := live j ((List.mem_cons.mp h).resolve_left e)
    exact ⟨x,by simp [Bridge.set,e,r]⟩

def available (ids : List Nat) : Expr → Bool
  | .localVar i => ids.contains i
  | .lit _ | .flag _ => true
  | _ => false

def inputs (f g : Schema.Func) (ids : List Nat) : Nat → List Schema.Arg → Option Unit
  | _, [] => some ()
  | n, .Value a :: rest => do
    let k ← slot g n
    let (src,e) ← operand f a
    guard (src = k ∧ plain f k e = true ∧ available ids e = true)
    inputs f g ids (n+1) rest
  | _, _ => none

variable {s : State} {f g : Schema.Func} {p : Schema.Program} {ids : List Nat}

private theorem initialized {e : Expr} (live : Live ids s) (ok : available ids e = true) :
    ∃ x, eval s none e = some x := by
  cases e <;> simp [available] at ok
  case localVar i => exact live i ok
  case lit => exact ⟨_,rfl⟩
  case flag => exact ⟨_,rfl⟩

theorem arguments {n : Nat} {args : List Schema.Arg} (frame : Frame f s) (live : Live ids s)
    (ok : inputs f g ids n args = some ()) :
    ∃ vs, Calls.readArgs f s args = some vs ∧ vs.length = args.length ∧
      ∀ i x, vs[i]? = some x → ∃ k, slot g (n+i) = some k ∧ k.fits x := by
  induction args generalizing n with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons a args ih =>
    cases a <;> try contradiction
    case Value a =>
      rw [inputs] at ok
      obtain ⟨k,dest,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨src,e⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨_,fits,init⟩,ok⟩ := guard_ok ok
      obtain ⟨v,val⟩ := initialized live init
      obtain ⟨vs,seen,length,typed⟩ := ih ok
      refine ⟨v :: vs,?_,by simp [length],?_⟩
      · simp [Calls.readArgs,read,val,seen]
      · intro i x h
        cases i with
        | zero =>
          cases h
          exact ⟨k,dest,plain_fit frame fits val⟩
        | succ i =>
          rw [show n+(i+1) = n+1+i by omega]
          exact typed i x h

def target (p : Schema.Program) (f : Schema.Func) (ids : List Nat)
    (a i : Nat) (args : List Schema.Arg) : Option Unit := do
  let g ← p.fns[i]?
  let b ← body g
  guard (5 ≤ i ∧ p.entry ≠ some i ∧ args.length = g.params.length ∧
    b.pre.isEmpty = true ∧ slot f a = some b.ret)
  inputs f g ids 0 args

def scan (p : Schema.Program) (f : Schema.Func) : List Command → List Nat → Option Unit
  | [.finish], _ => some ()
  | .copy a i :: ds, ids => do
    let k ← slot f i
    guard (i ∈ ids ∧ a ∉ ids ∧ slot f a = some k)
    scan p f ds (a :: ids)
  | .call a i args :: ds, ids => do
    guard (a ∉ ids)
    target p f ids a i args
    scan p f ds (a :: ids)
  | _, _ => none

theorem complete {ds : List Command} (checked : Auto.Correct p)
    (frame : Frame f s) (live : Live ids s) (ok : scan p f ds ids = some ()) :
    Complete p f ds s := by
  induction ds generalizing ids s with
  | nil => contradiction
  | cons d ds ih =>
    cases d with
    | finish =>
      cases ds with
      | cons => contradiction
      | nil =>
        refine ⟨s,[],frame,by simp,fun v ys => ⟨?_,?_⟩⟩
        · intro ran
          cases ran
          exact ⟨rfl,rfl⟩
        · rintro ⟨rfl,rfl⟩
          exact .finish _
    | copy a i =>
      rw [scan] at ok
      obtain ⟨k,src,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨known,_,dst⟩,rest⟩ := guard_ok ok
      obtain ⟨x,val⟩ := live i known
      obtain ⟨ty,src',fit⟩ := frame i x val
      cases Option.some.inj (src.symm.trans src')
      obtain ⟨t,tr,typed,results,only⟩ := ih (frame_set frame dst fit) (live_set live) rest
      refine ⟨t,tr,typed,results,fun v ys => ⟨?_,fun eq => .copy val ((only v ys).mpr eq)⟩⟩
      intro ran
      cases ran with
      | copy seen more =>
        cases Option.some.inj (val.symm.trans seen)
        exact (only _ _).mp more
    | call a i args =>
      rw [scan] at ok
      obtain ⟨_,ok⟩ := guard_ok ok
      obtain ⟨_,call,rest⟩ := Option.bind_eq_some_iff.mp ok
      rw [target] at call
      obtain ⟨g,pos,call⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨b,read,call⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨⟨idx,nonentry,arity,pre,dst⟩,ins⟩ := guard_ok call
      obtain ⟨vs,actuals,len,typed⟩ := arguments frame live ins
      have adm : Admitted g b vs := by
        refine ⟨len.trans arity,?_,?_⟩
        · simpa [Frame,initial] using typed
        · simp [TrueAt,List.isEmpty_iff.mp pre]
      obtain ⟨b',read',correct⟩ := checked i g idx nonentry pos
      cases Option.some.inj (read.symm.trans read')
      obtain ⟨u,x,ans,unique⟩ := correct vs adm
      obtain ⟨t,tr,fit,results,only⟩ :=
        ih (frame_set frame dst ans.2.1) (live_set live) rest
      refine ⟨t,⟨i,vs,u,x⟩ :: tr,fit,?_,fun v ys => ⟨?_,?_⟩⟩
      · exact List.forall_mem_cons.mpr ⟨⟨g,b,pos,read,adm,ans⟩,results⟩
      · intro ran
        cases ran with
        | call pos' read' actuals' invoked more =>
          cases Option.some.inj (pos.symm.trans pos')
          cases Option.some.inj (read.symm.trans read')
          cases Option.some.inj (actuals.symm.trans actuals')
          obtain ⟨rfl,rfl⟩ := (unique _ _).mp invoked
          obtain ⟨rfl,rfl⟩ := (only _ _).mp more
          exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact .call pos read actuals ((unique _ _).mpr ⟨rfl,rfl⟩) ((only _ _).mpr ⟨rfl,rfl⟩)

#print axioms arguments
#print axioms complete
end Makoto.S1.CoreVC.Native.Entry
