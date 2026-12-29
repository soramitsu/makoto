import HostHeapAcrossLocal

/-! A finite scan of ordinary calls. At a direct edge check the real
    callee body from the function table, starting at its declared entry
    state. Search fuel bounds the scan, not the machine's call depth. -/
namespace Makoto.S1.HostReserve.StaticBox.Across
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev Scan := Func → Static.St → Block → Option (Static.St × Cost)

def allocation (p : Schema.Program) (f : Func) (st : Static.St) (op : StmtKind) : Option Static.St := do
  let (l,i,arg) ← BoxOracle.select op
  guard (Calls.gentle f op = true)
  BoxOracle.check p f st l i arg

def exit (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Bool
  | .Return arg => Calls.gentle f (.Return arg) &&
    (StaticFlow.action p f (fun _ => false) (.Return arg) st).isSome
  | _ => false

def bodyCost (p : Schema.Program) (visit : Scan) (f : Func) : Option Cost := do
  guard (Calls.declared p f = true)
  let code ← f.body
  let ret ← code.getLast?
  let (z,a) ← visit f (Static.begin f) code.dropLast
  guard (exit p f z ret.kind = true)
  return a

def ordinaryCall (p : Schema.Program) (visit : Scan) (f : Func) (st : Static.St) :
    StmtKind → Option (Static.St × Cost)
  | .Call dst (.Fn i) args ghosts => do
    let g ← p.fns[i]?
    guard (g.intrinsic.isNone && Calls.gentle f (.Call dst (.Fn i) args ghosts))
    let u ← Calls.callee StaticFlow.borrow p f st dst i args ghosts
    let child ← bodyCost p visit g
    return (u,child.nested)
  | _ => none

def edge (p : Schema.Program) (visit : Scan) (f : Func) (st : Static.St) (op : StmtKind) :
    Option (Static.St × Cost) :=
  match localStep p f st op with
  | some u => some (u,⟨1,0,0⟩)
  | none => match allocation p f st op with
    | some u => some (u,⟨1,1,0⟩)
    | none => ordinaryCall p visit f st op

def scan (p : Schema.Program) : Nat → Scan
  | _,_,st,[] => some (st,⟨0,0,0⟩)
  | 0,_,_,_::_ => none
  | n+1,f,st,x::xs => do
    let (u,a) ← edge p (scan p n) f st x.kind
    let (z,b) ← scan p n f u xs
    return (z,a.thenDo b)

structure Bound where
  ticks : Nat
  draws : Nat
  depth : Nat

/-- Charge one step for the final return and one level for the root. -/
def total (a : Cost) : Bound := ⟨a.ticks+1,a.draws,a.extra+1⟩

def measure (p : Schema.Program) (f : Func) (n : Nat) : Option Bound :=
  (bodyCost p (scan p n) f).map total

def Sound (p : Schema.Program) (visit : Scan) :=
  ∀ {f st code u a}, visit f st code = some (u,a) →
    Runs p f st code u a ∧ a.draws ≤ a.ticks

variable {p : Schema.Program} {f : Func} {st u : Static.St} {a : Cost}
    {op : StmtKind} {site : Nat} {loc : Span} {visit : Scan}

theorem body (sub : Sound p visit) (ok : bodyCost p visit f = some a) :
    Calls.declared p f = true ∧ a.draws ≤ a.ticks ∧
    ∃ code z arg site loc done, f.body = some (code ++ [⟨.Return arg,site,loc⟩]) ∧
      Runs p f (Static.begin f) code z a ∧ Calls.gentle f (.Return arg) = true ∧
      StaticFlow.action p f (fun _ => false) (.Return arg) z = some done := by
  simp only [bodyCost,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,decl,full,fn,⟨kind,q,sp⟩,last,z,cost,checked,_,leave,rfl⟩ := ok
  obtain ⟨code,rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [List.dropLast_concat] at checked
  obtain ⟨run,bound⟩ := sub checked
  change exit p f z kind = true at leave
  unfold exit at leave
  split at leave <;> try contradiction
  obtain ⟨quiet,done,act⟩ := (Bool.and_eq_true_iff.mp leave).imp_right Option.isSome_iff_exists.mp
  exact ⟨decl,bound,code,z,_,q,sp,done,fn,run,quiet,act⟩

theorem checkedEdge (sub : Sound p visit) (ok : edge p visit f st op = some (u,a)) :
    Runs p f st [⟨op,site,loc⟩] u a ∧ a.draws ≤ a.ticks := by
  unfold edge at ok
  split at ok
  · cases ok
    exact ⟨ordinary (by assumption),by decide⟩
  split at ok
  · rename_i z selected
    cases ok
    simp only [allocation,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at selected
    obtain ⟨l,i,arg,which,_,quiet,alloc⟩ := selected
    unfold BoxOracle.select at which
    split at which <;> try contradiction
    cases which
    exact ⟨allocate alloc quiet,by decide⟩
  unfold ordinaryCall at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Bool.and_eq_true,Option.isNone_iff_eq_none,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨g,fn,_,⟨plain,quiet⟩,_,callee,child,checked,rfl,rfl⟩ := ok
  obtain ⟨decl,size,_,_,_,_,_,_,code,block,exitQuiet,leave⟩ := body sub checked
  exact ⟨invoke fn code plain decl quiet callee block exitQuiet leave,by simp only [Cost.nested]; omega⟩

theorem scanned (p : Schema.Program) (n : Nat) : Sound p (scan p n) := by
  induction n with
  | zero =>
    intro f st code u a ok
    cases code <;> cases ok
    exact ⟨empty,by decide⟩
  | succ n ih =>
    intro f st code u a ok
    cases code with
    | nil =>
      cases ok
      exact ⟨empty,by decide⟩
    | cons x xs =>
      obtain ⟨op,site,loc⟩ := x
      simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
      obtain ⟨mid,b,step,_,c,tail,rfl,rfl⟩ := ok
      obtain ⟨one,first⟩ := checkedEdge (site := site) (loc := loc) ih step
      obtain ⟨two,second⟩ := ih tail
      exact ⟨thenDo one two,Nat.add_le_add first second⟩

#print axioms body
#print axioms checkedEdge
#print axioms scanned

end Makoto.S1.HostReserve.StaticBox.Across
