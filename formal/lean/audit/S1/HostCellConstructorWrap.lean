import HostCellConstructorSchedule

/-! Transfer a raw cell handle to SharedTryNew. The wrapper must
    match the published record and consumes one allocation answer
    even on refusal. The ordinary store has a hole at each handle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {j : Site} {f g : Func} {i tag : Nat} {h : Handle} {a : Makoto.S1.Value}
    {ty : Schema.Ty}

def handle : Schema.Ty → Makoto.S1.Value → Option Handle
  | .Mutex (.Refined t),.mutex id => some ⟨id,.mutex,t⟩
  | .Atomic (.Int .U64),.atomic id => some ⟨id,.atomic,3⟩
  | _,_ => none

def carrier (h : Handle) : Schema.Ty :=
  match h.kind with
  | .mutex => .Mutex (.Refined h.tag)
  | .atomic => .Atomic (.Int .U64)

theorem recognized (ok : handle ty a = some h) : a = raw h ∧ ty = carrier h := by
  unfold handle at ok
  split at ok <;> try contradiction
  all_goals cases ok; exact ⟨rfl,rfl⟩

def spelling (g : Func) := ((g.name.name.drop 15).dropEnd 1).toString

structure Wrap where
  site : Site
  src : Nat
  cell : Handle

def wrapper (p : Schema.Program) (b : Raw.Budget) (q : Node obs) : Option Wrap := do
  let j ← current q
  let (f,g) ← caller p b q j
  let .Move i := j.arg | none
  let localDecl ← f.locals[i]?
  let a ← q.aux i
  let h ← handle localDecl.ty a
  guard (i != j.dst && !localDecl.ghost && !q.data.host.calls.live.views.contains i &&
    f.effects.contains .Alloc && 0 < h.id &&
    (store q).locals[i]? == some Raw.Full.empty &&
    EchoShared.localTypes f [(j.dst,.Option (.Shared localDecl.ty))] &&
    EchoShared.matchesRecord p j.fid localDecl.ty (spelling g) .SharedTryNew)
  return ⟨j,i,h⟩

variable {x : Wrap}

def result (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (x : Wrap) (o : Heap.Oracle) :=
  published o q (next p b q) x.site.dst x.src x.cell

structure Verified (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (x : Wrap) : Prop where
  call : ∃ f g decl record, Called p b q x.site f g ∧ x.site.arg = .Move x.src ∧
    .Alloc ∈ f.effects ∧ f.locals[x.src]? = some decl ∧ decl.ghost = false ∧
    decl.ty = carrier x.cell ∧ handle decl.ty (raw x.cell) = some x.cell ∧
    x.src ∉ q.data.host.calls.live.views ∧
    EchoShared.localTypes f [(x.site.dst,.Option (.Shared decl.ty))] = true ∧
    Heap.Contracts.record decl.ty (spelling g) .SharedTryNew = some record ∧
    g.json = record.json
  fetched : current q = some x.site
  positive : 0 < x.cell.id
  distinct : x.src ≠ x.site.dst
  blank : (store q).locals[x.src]? = some Raw.Full.empty
  prior : q.aux x.src = some (raw x.cell)

theorem verified (ok : wrapper p b q = some x) : Verified p b q x := by
  simp only [wrapper,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨j,read,f,g,fn,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i src arg
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨decl,localAt,a,slot,h,typed,_,⟨⟨⟨⟨⟨⟨⟨ne,clear⟩,write⟩,effect⟩,pos⟩,blank⟩,dest⟩,matches'⟩,rfl⟩ := ok
  have facts := called read fn
  obtain ⟨_,record,there,canonical,eq⟩ := EchoShared.sameRecord matches'
  cases Option.some.inj (facts.target.symm.trans there)
  obtain ⟨same,ty⟩ := recognized typed
  exact ⟨⟨f,g,decl,record,facts,arg,by simpa using effect,localAt,clear,ty,by rw [← same]; exact typed,
    by simpa using write,
    dest,canonical,eq⟩,read,pos,ne,blank,by rw [same] at slot; exact slot⟩

theorem exclusive (ok : Verified p b q x) : make p b q = none := by
  obtain ⟨_,_,_,_,_,arg,_⟩ := ok.call
  cases made : make p b q with
  | none => rfl
  | some d =>
    have creation := prepared made
    have site : d.atSite = x.site := by
      simp only [make,ok.fetched,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
        Prod.exists,Calls.guarded,Option.pure_def,Option.some.injEq] at made
      obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := made
      rfl
    obtain ⟨_,_,_,item⟩ := creation.source
    obtain ⟨_,_,_,layout⟩ := item.layout
    rw [site] at layout
    cases kind : d.cell.kind <;> rw [kind] at layout
    case mutex =>
      obtain ⟨_,_,i,read,_,empty,_⟩ := layout
      rw [arg] at read
      cases read
      rw [ok.prior] at empty
      contradiction
    case atomic =>
      obtain ⟨_,_,_,_,read⟩ := layout
      rw [arg] at read
      contradiction

theorem transferred (ok : Verified p b q x) (apart : Separate q) (o : Heap.Oracle) :
    let s := result p b q x o
    Separate s ∧ s.aux x.src = none ∧
    s.aux x.site.dst = some (.optional (if o q.data.next then some (wrapped x.cell) else none)) ∧
    s.data.next = q.data.next+1 ∧ s.data.host = q.data.host ∧ s.data.stock = q.data.stock ∧
    Heap.run o q.data.next (.sharedTryNew (raw x.cell)) =
      some (.allocated (if o q.data.next then some (raw x.cell) else none),s.data.next) ∧
    ∀ i, i ≠ x.src → i ≠ x.site.dst → s.aux i = q.aux i := by
  obtain ⟨_,_,_,_,call,_⟩ := ok.call
  obtain ⟨clear,wrapped,nextAt,host,stock,other⟩ :=
    publishedSlots (q := q) (o := o) (h := x.cell) (ctrl := next p b q) ok.distinct
  exact ⟨publishedSeparate apart call.free,clear,wrapped,nextAt,host,stock,rfl,other⟩

#print axioms verified
#print axioms exclusive
#print axioms transferred

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
