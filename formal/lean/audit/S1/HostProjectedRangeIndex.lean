import HostProjectedRangeFlow

/-! Discharge bounds checks using the actual current word and
    the static type at the selected row. A move may not remove the
    root being indexed. Vector capacity is never a length proof. -/
namespace Makoto.S1.HostReserve.Projected.Ranges
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {facts : Facts} {x : Int}

variable {q : Schema.Place} {st : Static.St}

def inBounds (p : Schema.Program) (f : Func) (facts : Facts)
    (o : Schema.Operand) (q : Schema.Place) : Bool :=
  (cut q.proj).isNone && decide (q.localId ∉ Calls.moved o) &&
  (f.locals[q.localId]?).any fun root =>
    (Static.follow p (fun _ _ _ => true) [] root.ty q.proj).any fun ty =>
      (Static.row p ty).any fun row => row.2.any fun n => reads facts o n

def examines (p : Schema.Program) (fid : Nat) (facts : Facts) : StmtKind → Bool
  | .BoundsCheck _ o q => (p.fns[fid]?).any fun f => inBounds p f facts o q
  | _ => true

def current (p : Schema.Program) (c : Config Window) (facts : Facts) : Bool :=
  match c.live.stack with
  | .block x::_ => match machine.fetch x with
    | some (stmt,_) => examines p c.live.fid facts stmt.kind
    | _ => true
  | _ => true

theorem contained (h : Valid s facts) (cert : inBounds p f facts o q = true)
    (typed : Static.Models p f st s) : ¬ OutOfRange s o q := by
  rintro ⟨i,t,w,read,row,outside⟩
  simp only [inBounds,Bool.and_eq_true,Option.isNone_iff_eq_none,Option.any_eq_true,
    Prod.exists,decide_eq_true_eq] at cert
  obtain ⟨⟨alone,other⟩,decl,fn,ty,types,elt,n,size,len,rfl,bound⟩ := cert
  have range := limit h bound read
  rw [rowAt,alone] at row
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at row
  obtain ⟨root,pi,x,hit,_,isRow,rfl⟩ := row
  have slot := (Calls.operandSame other read).2.symm.trans (atPlace hit).1
  have good := typed.typed _ _ _ slot fn
  have place := (Static.lands (Static.locatedWalk hit) good types).1
  have live : x.kind ≠ .hole := by
    intro hole
    rw [hole] at isRow
    contradiction
  obtain ⟨_,_,rfl,_,_,length,_⟩ := Static.ofRow size place live
  exact outside (by simpa [Full.Value.children,length _ rfl] using range)

theorem noBounds (ready : CallsFlow.Ready p ids root a c m)
    (holds : Valid m.host.calls.live.store facts) (checked : current p c facts = true) :
    ¬ Flow.Bad c m := by
  obtain ⟨f,L,st,fid,saved,tick,k,rfl,h,_⟩ := ready
  rintro ⟨_,x,_,_,_,_,top,found,_,o,q,rfl,outside⟩
  have fn : p.fns[fid]? = some f := h.index ▸ h.standing.fn
  simp only [current,top,found] at checked
  simp only [examines,CallsFlow.pc,CallsFlow.frame,fn,
    Option.any_some] at checked
  exact contained holds checked h.active.model outside

#print axioms contained
#print axioms noBounds
end Makoto.S1.HostReserve.Projected.Ranges
