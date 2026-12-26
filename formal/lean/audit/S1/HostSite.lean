import HostActual

/-! Preparation of a direct Core host call. Decode the positional signature
    and ordinary arguments first. Permit at most one whole writable byte
    buffer. Neither that buffer nor the result may be reused as a source
    in the call, including as an index in another argument. -/
namespace Makoto.S1.HostLive
open Schema
set_option autoImplicit false

def mentions : Arg → List Nat
  | .Value (.Copy i) | .Value (.Move i) => [i]
  | .Shared q | .Mut q => q.localId :: q.proj.flatMap fun
    | .Index i => [i]
    | .Range i j => [i,j]
    | _ => []
  | _ => []

def mutableRoot (f : Func) (j : Nat) : Bool :=
  match f.locals[j]? with
  | none => false
  | some d => !d.ghost && match f.params.find? (·.localId == j) with
    | some q => q.mode == .RefMut
    | none => d.isMutable

def resultSlot (f : Func) (dst : Nat) : Bool :=
  match f.locals[dst]? with
  | some d => !d.ghost && !d.isMutable && decide (d.ty = .Int .I64) &&
      (match d.origin with | .Temp _ => true | _ => false) &&
      !(f.params.any (·.localId == dst))
  | none => false

def independent (f : Func) (args : List Arg) (dst : Nat) (slot : Option Nat) : Bool :=
  let used := args.flatMap mentions
  !(used.contains dst) &&
    match slot with
    | some j => j != dst && mutableRoot f j && used.count j == 1
    | none => true

def selectOutput (xs : List Actual) : Option (Option Nat × Host.Bytes) :=
  match xs.filterMap Actual.output with
  | [] => some (none,[])
  | [(j,old)] => some (some j,old)
  | _ => none

structure Site where
  op : HostOp
  dst : Nat
  callee : Nat
  actuals : List Actual
  slot : Option Nat
  old : Host.Bytes

def available (s : Raw.Full.Store) (dst : Nat) : Bool :=
  match s.locals[dst]? with
  | some (.node .hole []) | some (.node (.number _ .I64) []) => true
  | _ => false

def clear (s : Raw.Full.Store) (dst : Nat) (slot : Option Nat) : Bool :=
  s.tickets.all (fun x => x.dst != dst && some x.dst != slot)

def inspect (p : Schema.Program) (f : Func) (s : Raw.Full.Store) (read : Arg → Option Actual) :
    StmtKind → Option Site
  | .Call (some dst) (.Fn i) args [] => do
    let g ← p.fns[i]?
    let op ← HostDispatch.metadata g
    guard (HostSignatures.accepts op g)
    guard (g.effects.all fun e => f.effects.contains e)
    guard (resultSlot f dst && available s dst)
    let xs ← args.mapM read
    guard (xs.map Actual.param = HostSignatures.params op)
    let (slot,old) ← selectOutput xs
    guard (independent f args dst slot && clear s dst slot)
    return ⟨op,dst,i,xs,slot,old⟩
  | _ => none

variable {p : Schema.Program} {f : Func} {s : Raw.Full.Store} {k : StmtKind}
  {site : Site} {read : Arg → Option Actual}

def Sources (s : Raw.Full.Store) (read : Arg → Option Actual) : Prop :=
  ∀ {arg j bs}, read arg = some (.buffer j bs) →
    arg = .Mut ⟨j,[]⟩ ∧ s.locals[j]? = some (encode bs)

structure Ready (p : Schema.Program) (f : Func) (s : Raw.Full.Store) (k : StmtKind)
    (read : Arg → Option Actual) (site : Site) : Prop where
  signature : ∃ g, p.fns[site.callee]? = some g ∧ HostSignatures.accepts site.op g = true ∧
    ∀ e ∈ g.effects, e ∈ f.effects
  arguments : ∃ args, k = .Call (some site.dst) (.Fn site.callee) args [] ∧
    args.mapM read = some site.actuals ∧ independent f args site.dst site.slot = true
  layout : site.actuals.map Actual.param = HostSignatures.params site.op
  destination : resultSlot f site.dst = true
  vacant : ∃ v, s.locals[site.dst]? = some v ∧ v.owners = []
  output : selectOutput site.actuals = some (site.slot,site.old)
  source : ∀ j, site.slot = some j → s.locals[j]? = some (encode site.old) ∧ j ≠ site.dst
  tickets : clear s site.dst site.slot = true

private theorem obtained {args : List Arg} {xs : List Actual} {x : Actual}
    (ok : args.mapM read = some xs) (member : x ∈ xs) :
    ∃ arg ∈ args, read arg = some x := by
  induction args generalizing xs with
  | nil =>
    simp at ok
    subst xs
    contradiction
  | cons a args ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨y,first,ys,rest,rfl⟩ := ok
    rcases List.mem_cons.mp member with eq | next
    · exact ⟨a,by simp,eq.symm ▸ first⟩
    · obtain ⟨b,inside,h⟩ := ih rest next
      exact ⟨b,List.mem_cons_of_mem a inside,h⟩

theorem availableFree {d : Nat} (ok : available s d = true) :
    ∃ v, s.locals[d]? = some v ∧ v.owners = [] := by
  unfold available at ok
  split at ok
  · exact ⟨_,by assumption,by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
  · exact ⟨_,by assumption,by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
  · contradiction

theorem fromActuals {args : List Arg} {xs : List Actual} {j : Nat} {bs : Host.Bytes}
    (ok : args.mapM read = some xs)
    (sel : selectOutput xs = some (some j,bs)) :
    ∃ a ∈ args, read a = some (.buffer j bs) := by
  have inside : (j,bs) ∈ xs.filterMap Actual.output := by
    unfold selectOutput at sel
    split at sel
    · cases sel
    · cases sel
      simp [*]
    · contradiction
  obtain ⟨x,member,eq⟩ := List.mem_filterMap.mp inside
  obtain ⟨a,ha,h⟩ := obtained ok member
  cases x <;> simp only [Actual.output,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨a,ha,h⟩

theorem selected {args : List Arg} {xs : List Actual} {j : Nat} {bs : Host.Bytes}
    (reads : Sources s read) (ok : args.mapM read = some xs)
    (sel : selectOutput xs = some (some j,bs)) :
    .Mut ⟨j,[]⟩ ∈ args ∧ s.locals[j]? = some (encode bs) := by
  obtain ⟨a,ha,h⟩ := fromActuals ok sel
  obtain ⟨rfl,hb⟩ := reads h
  exact ⟨ha,hb⟩

private theorem test {P : Prop} [Decidable P] {u : Unit} : (guard P : Option Unit) = some u ↔ P := by
  by_cases yes : P <;> simp [guard,yes]

theorem inspectReady (reads : Sources s read) (ok : inspect p f s read k = some site) :
    Ready p f s k read site := by
  unfold inspect at ok
  split at ok
  · rename_i dst i args
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,test,
      Option.pure_def,Option.some.injEq,Prod.exists,Bool.and_eq_true] at ok
    obtain ⟨g,fn,op,_,_,valid,_,effects,_,⟨temp,free⟩,xs,passed,_,layout,
      slot,old,out,_,⟨separate,clean⟩,rfl⟩ := ok
    refine ⟨⟨g,fn,valid,?_⟩,⟨args,rfl,passed,separate⟩,layout,temp,availableFree free,out,?_,clean⟩
    · simpa [List.all_eq_true] using effects
    · intro j eq
      change slot = some j at eq
      subst slot
      simp only [independent,Bool.and_eq_true,bne_iff_ne] at separate
      exact ⟨(selected reads passed out).2,separate.2.1.1⟩
  · contradiction

#print axioms inspectReady
end Makoto.S1.HostLive
