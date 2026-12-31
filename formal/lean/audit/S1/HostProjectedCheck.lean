import HostHeapVecArguments

/-! Compile a reserve call at an arbitrary writable vector place.
    This is a separate rule. HostReserve.prepare itself accepts only
    a whole local. Index evidence comes from the static state. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

structure Plan where
  dst : Nat
  fn : Nat
  target : Schema.Place
  count : Schema.Operand
  elem : Schema.Ty
  width : Nat

def Plan.call (r : Plan) : StmtKind :=
  .Call (some r.dst) (.Fn r.fn) [.Mut r.target,.Value r.count] []

def compile (p : Schema.Program) (f : Func) (st : Static.St) :
    StmtKind → Option (Plan × Static.St)
  | .Call (some l) (.Fn j) [.Mut v,.Value arg] [] => do
    let g ← p.fns[j]?
    let .Vec ty ← Static.place p f st v | none
    let w ← stride ty
    let r : Plan := ⟨l,j,v,arg,ty,w⟩
    guard (signature p f g ty ∧ mutableRoot f v.localId ∧ destination f l ∧
      Calls.gentle f r.call ∧ st.ready v ∧ RandomReady.count f st arg ∧
      v.localId ≠ l ∧ Static.mentions l v.proj = false)
    let changed ← st.fill v false
    let final ← changed.set l true false
    return (r,final)
  | _ => none

structure Rule (p : Schema.Program) (f : Func) (st : Static.St) (k : StmtKind)
    (r : Plan) (u : Static.St) : Prop where
  syntaxAt : k = r.call
  record : ∃ g, p.fns[r.fn]? = some g ∧ signature p f g r.elem = true
  place : Static.place p f st r.target = some (.Vec r.elem)
  width : stride r.elem = some r.width
  mutable : mutableRoot f r.target.localId = true
  output : destination f r.dst = true
  quiet : Calls.gentle f r.call = true
  ready : st.ready r.target = true
  scalar : RandomReady.count f st r.count = true
  distinct : r.target.localId ≠ r.dst
  independent : Static.mentions r.dst r.target.proj = false
  update : ∃ mid, st.fill r.target false = some mid ∧ mid.set r.dst true false = some u

variable {r : Plan}

theorem checked (ok : compile p f st k = some (r,u)) : Rule p f st k r u := by
  unfold compile at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,fn,ty,slot,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨width,size,_,⟨sig,writeable,dest,quiet,ready,count,ne,far⟩,a,fill,_,put,rfl,rfl⟩ := ok
  exact ⟨rfl,⟨g,fn,sig⟩,slot,size,writeable,dest,quiet,ready,count,ne,far,⟨a,fill,put⟩⟩

theorem Rule.marked (rule : Rule p f st k r u) :
    HostReserve.marked p k = true ∧ Effect.Alloc ∈ f.effects := by
  obtain ⟨g,fn,sig⟩ := rule.record
  obtain ⟨intr,_,_,alloc⟩ := bodyless sig
  exact ⟨by simp [rule.syntaxAt,Plan.call,HostReserve.marked,fn,intr],alloc⟩

theorem Rule.blank (rule : Rule p f st k r u) (model : Static.Models p f st s) :
    (∃ d, f.locals[r.dst]? = some d ∧ d.ty = .Bool) ∧
    (∃ v, s.locals[r.dst]? = some v ∧ v.owners = []) := by
  have output := rule.output
  unfold destination at output
  split at output <;> try contradiction
  rename_i idx
  have lt : r.dst < s.locals.length := by
    rw [model.size]
    exact (List.getElem?_eq_some_iff.mp idx).choose
  have slot := List.getElem?_eq_getElem lt
  refine ⟨⟨_,idx,rfl⟩,_,slot,?_⟩
  generalize eq : s.locals[r.dst] = v at *
  have typed : Static.Has p true .Bool v := model.typed _ _ _ slot idx
  cases typed <;> simp [empty,Full.Value.owners,Kind.owns]

#print axioms checked
#print axioms Rule.marked
#print axioms Rule.blank
end Makoto.S1.HostReserve.Projected
