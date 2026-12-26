import Stacks
import DataCallRun
import DataBytes

/-! Adapt the decoded echo mutex operation to the existing lock action.
    Full.Store has no shared-handle constructor. The caller supplies an
    external resolver for its handle slots, separate from the two U64
    captures. There is no assumption that a whole service frame is typed. -/
namespace Makoto.S1.EchoLock
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev V := Raw.Full.Value
abbrev CellId := Tasks.CellId

def stats (received sent : Int) : V :=
  .node (.record 1) [number received .U64,number sent .U64]

def statsValue : V → Bool
  | .node (.record 1) [.node (.number r .U64) [],.node (.number s .U64) []] =>
    Raw.Data.inRange .U64 r && Raw.Data.inRange .U64 s && decide (s ≤ r)
  | _ => false

/-- Both extra arguments are shared places, in source order. -/
def kind : StmtKind :=
  .WithLock none ⟨1,[.Deref]⟩ 13 [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩]

def site : Stmt → Bool
  | ⟨.WithLock none ⟨1,[.Deref]⟩ 13 [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩],47,_⟩ => true
  | _ => false

theorem siteExact {stmt : Stmt} (ok : site stmt = true) : stmt = ⟨kind,47,stmt.span⟩ := by
  unfold site at ok
  split at ok <;> first | rfl | contradiction

def plainBody : Nat → Raw.Block → Bool
  | 0,_ => false
  | _+1,[] => true
  | n+1,stmt::tail =>
    (match stmt.kind with
    | .Let .. | .Assign .. | .Return .. => true
    | .If _ l r => plainBody n l && plainBody n r
    | _ => false) && plainBody n tail

def service (f : Func) : Bool := Id.run do
  let some d := f.locals[1]? | return false
  let .Shared (.Mutex (.Refined 2)) := d.ty | return false
  let some x := f.locals[16]? | return false
  let some y := f.locals[17]? | return false
  let .Int .U64 := x.ty | return false
  let .Int .U64 := y.ty | return false
  return !d.ghost && !x.ghost && !y.ghost && f.name.modName == "main" &&
    f.name.name == "serve_connection" && f.effects.contains .Thread

def callbackBody : Option Raw.Block → Bool
  | some [⟨.Call none (.Fn 16) [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Copy 2)] [],0,_⟩,
          ⟨.Return none,1,_⟩] => true
  | _ => false

def signature (g : Func) : Bool :=
  match g.params,g.ret with
  | [⟨0,.RefMut⟩,⟨1,.Ref⟩,⟨2,.Ref⟩],.Unit => true
  | _,_ => false

def closure (g : Func) : Bool :=
  signature g && callbackBody g.body && g.effects.isEmpty && g.intrinsic.isNone &&
    !g.mayDiverge && g.locals.all (!·.ghost) &&
    (match (g.locals.map (·.ty) : List Schema.Ty) with
    | [.Refined 2,.Int .U64,.Int .U64] => true
    | _ => false)

def recorder (f : Func) : Bool := Id.run do
  let [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] := f.params | return false
  let [.Refined 2,.Int .U64,.Int .U64] := ((f.locals.take 3).map (·.ty) : List Schema.Ty)
    | return false
  let .Unit := f.ret | return false
  let some body := f.body | return false
  return f.name.modName == "echo" && f.name.name == "record" && f.effects.isEmpty &&
    f.intrinsic.isNone && !f.mayDiverge && f.locals.all (!·.ghost) && plainBody 64 body

def program (p : Schema.Program) : Bool :=
  p.package == "echo" && (p.fns[7]?).any service &&
    (p.fns[13]?).any closure && (p.fns[16]?).any recorder

structure Frame where
  store : Store
  mutex : Nat → Option CellId

structure Request where
  id : CellId
  got : V
  put : V

def arguments (q : Request) (old : V) := [old,q.got,q.put]

def capture (p : Schema.Program) (stmt : Stmt) (s : Frame) : Option Request := do
  guard (program p && site stmt)
  let id ← s.mutex 1
  guard (0 < id)
  let got ← load s.store ⟨16,[]⟩
  let put ← load s.store ⟨17,[]⟩
  guard (fits p false 64 (.Int .U64) got && fits p false 64 (.Int .U64) put)
  return ⟨id,got,put⟩

variable {p : Schema.Program} {g : Func} {stmt : Stmt} {s : Frame} {q : Request}
  {old new result : V} {budget : Raw.Budget} {fuel : Nat}

theorem callback (checked : program p = true) :
    ∃ g, p.fns[13]? = some g ∧ g.params = [⟨0,.RefMut⟩,⟨1,.Ref⟩,⟨2,.Ref⟩] ∧
      g.ret = .Unit ∧ ∃ code, g.body = some code := by
  simp only [program,Bool.and_eq_true,Option.any_eq_true] at checked
  obtain ⟨⟨_,g,at',ok⟩,_⟩ := checked
  refine ⟨g,at',?_⟩
  simp only [closure,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨sig,body⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  unfold signature at sig
  split at sig <;> try contradiction
  refine ⟨by assumption,by assumption,?_⟩
  unfold callbackBody at body
  split at body <;> try contradiction
  exact ⟨_,by assumption⟩

theorem captured (ok : capture p stmt s = some q) :
    program p = true ∧ stmt = ⟨kind,47,stmt.span⟩ ∧ s.mutex 1 = some q.id ∧ 0 < q.id ∧
    load s.store ⟨16,[]⟩ = some q.got ∧ load s.store ⟨17,[]⟩ = some q.put ∧
    fits p false 64 (.Int .U64) q.got = true ∧ fits p false 64 (.Int .U64) q.put = true := by
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨_,⟨prog,where'⟩,id,link,_,pos,x,got,y,put,_,⟨xt,yt⟩,rfl⟩ := ok
  exact ⟨prog,siteExact where',link,pos,got,put,xt,yt⟩

/-- The actual shared arguments agree with Calls.lend and leave the
    caller intact. The exclusive argument is supplied at acquisition. -/
theorem borrowed (ok : capture p stmt s = some q) :
    Calls.lend p (fun _ => false) s.store 1 [⟨1,.Ref⟩,⟨2,.Ref⟩]
      [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩] =
        some ([q.got,q.put],[(1,some ⟨16,[]⟩),(2,some ⟨17,[]⟩)],[],s.store) := by
  obtain ⟨_,_,_,_,l,r,_⟩ := captured ok
  have first : view s.store ⟨16,[]⟩ false = some q.got := l
  have last : view s.store ⟨17,[]⟩ false = some q.put := r
  simp [Calls.lend,Calls.pass,first,last]

def run (p : Schema.Program) (b : Raw.Budget) (fuel : Nat) (q : Request)
    (old : V) : Except Makoto.S1.Fault (V × V) :=
  match Calls.enter p 13 (arguments q old) b fuel with
  | .rejected why i n => .error ⟨13,i,reprStr why,n⟩
  | .success out =>
    match out.memory.live.store.locals[0]? with
    | none => .error ⟨13,0,"missing exclusive result",0⟩
    | some after => .ok (after,out.value)

/-- Exact dynamic evidence. Both shared snapshots survive the nested
    call. No owned resource is left in any temporary or retired. -/
structure Evidence (p : Schema.Program) (b : Raw.Budget) (fuel : Nat) (q : Request)
    (old new result : V) (o : Calls.Good) : Prop where
  execution : Calls.enter p 13 (arguments q old) b fuel = .success o
  verified : Calls.Ensures p 13 (arguments q old) b fuel o
  exclusive : o.memory.live.store.locals[0]? = some new
  intact : new.live = true
  result : result = o.value
  got : o.memory.live.store.locals[1]? = some q.got
  put : o.memory.live.store.locals[2]? = some q.put
  retired : o.memory.live.store.retired = []
  owners : new.owners = []

theorem evidence (checked : program p = true) (free : old.owners = [])
    (done : run p budget fuel q old = .ok (new,result)) :
    ∃ o, Evidence p budget fuel q old new result o := by
  obtain ⟨g,index,params,_,_⟩ := callback checked
  unfold run at done
  split at done <;> try contradiction
  rename_i o exec
  split at done <;> try contradiction
  rename_i z slot
  cases done
  have verified := Calls.ensured exec
  obtain ⟨f,_,_,r,⟨_,at',_⟩,_,eq,_,_,_,_,views,muts,_,perm,_⟩ := verified
  rw [index] at at'
  cases at'
  have slots : o.memory.live.store = r := by rw [eq]; rfl
  have mutable := muts 0 (by simp [Calls.mutsOf,params,Calls.params])
  have got := views 1 (by simp [Calls.viewsOf,params,Calls.params])
  have put := views 2 (by simp [Calls.viewsOf,params,Calls.params])
  rw [← slots] at mutable got put perm
  simp only [Calls.intact,slot,Option.any_some,Bool.and_eq_true] at mutable
  have no : Calls.seen (Calls.viewsOf g) 0 (arguments q old) = [] := by
    simp [params,Calls.viewsOf,Calls.params,Calls.seen,arguments,List.zipIdx_cons,free]
  rw [no] at perm
  have nothing := List.Perm.eq_nil perm
  simp only [List.append_eq_nil_iff] at nothing
  have own : new.owners = [] := by
    have first := nothing.2.2
    cases eqList : o.memory.live.store.locals with
    | nil => rw [eqList] at slot; contradiction
    | cons x xs =>
      rw [eqList] at first slot
      cases slot
      simp [params,Calls.seen,Calls.viewsOf,Calls.params,List.zipIdx_cons] at first
      exact first.1
  exact ⟨o,exec,Calls.ensured exec,slot,mutable.1,rfl,got,put,nothing.2.1,own⟩

end Makoto.S1.EchoLock
