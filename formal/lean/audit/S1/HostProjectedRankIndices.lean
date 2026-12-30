import HostProjectedRankLive

/-! A separate syntactic criterion rules out bounds faults at known
    extents. Use the checked path to a nested array, never the capacity
    of a vector or the length of an unchecked slice. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

variable {q : Schema.Place} {st : Static.St} {value : Schema.ConstVal}

def safeIndex (p : Schema.Program) (f : Func) (q : Schema.Place)
    (value : Schema.ConstVal) : Bool :=
  (cut q.proj).isNone &&
  (f.locals[q.localId]?).any fun root =>
    (Static.follow p (fun _ _ _ => true) [] root.ty q.proj).any fun ty =>
      (Static.row p ty).any fun row => row.2.any fun (n : Nat) =>
        match constant value with
        | some (.node (.number i .Usize) []) => decide (0 ≤ i ∧ i < (n : Int))
        | _ => false

def clear (p : Schema.Program) (fid : Nat) : StmtKind → Bool
  | .BoundsCheck _ (.Const v) q => (p.fns[fid]?).any fun f => safeIndex p f q v
  | .BoundsCheck .. => false
  | _ => true

def site (p : Schema.Program) (c : Config Window) : Bool :=
  match c.live.stack with
  | .block x::_ => match machine.fetch x with
    | some (stmt,_) => clear p c.live.fid stmt.kind
    | none => true
  | _ => true

theorem inside (check : safeIndex p f q value = true)
    (typed : Static.Models p f st s) : ¬ OutOfRange s (.Const value) q := by
  rintro ⟨i,t,w,read,row,outside⟩
  simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at read
  obtain ⟨_,cn,rfl,rfl⟩ := read
  simp only [safeIndex,Bool.and_eq_true,Option.isNone_iff_eq_none,Option.any_eq_true,
    Prod.exists,cn,number,decide_eq_true_eq] at check
  obtain ⟨alone,decl,fn,ty,types,elt,n,size,len,eq,range⟩ := check
  cases eq
  rw [rowAt,alone] at row
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at row
  obtain ⟨root,pi,x,hit,_,isRow,rfl⟩ := row
  have good := typed.typed _ _ _ (atPlace hit).1 fn
  have place := (Static.lands (Static.locatedWalk hit) good types).1
  have live : x.kind ≠ .hole := by
    intro hole
    rw [hole] at isRow
    contradiction
  obtain ⟨_,_,rfl,_,_,length,_⟩ := Static.ofRow size place live
  exact outside (by simpa [Full.Value.children,length _ rfl] using range)

theorem noFault (ready : CallsFlow.Ready p ids root a c m) (checked : site p c = true) :
    ¬ Flow.Bad c m := by
  obtain ⟨f,L,st,fid,saved,tick,k,rfl,h,_⟩ := ready
  rintro ⟨_,x,_,_,_,_,top,found,_,o,q,rfl,outside⟩
  have fn : p.fns[fid]? = some f := h.index ▸ h.standing.fn
  simp only [site,top,found] at checked
  cases o <;> try contradiction
  simp only [clear,CallsFlow.pc,CallsFlow.frame,fn,Option.any_some] at checked
  exact inside checked h.active.model outside

#print axioms inside
#print axioms noFault
end Makoto.S1.HostReserve.Projected.Controls
