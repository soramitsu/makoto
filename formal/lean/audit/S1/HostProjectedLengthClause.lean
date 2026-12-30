import HostProjectedLengthObserve

/-! Recognize strict comparisons against a whole parameter's
    sequence length, including a view of a vector. Derive the entry
    relation from the actual Goal.Requires proposition. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

def sequence : Spec → Option Nat
  | ⟨.Local i,_,_⟩ => some i
  | ⟨.View ⟨.Local i,_,_⟩,.Seq _,_⟩ => some i
  | _ => none

def clause : Spec → Option (Nat × Nat)
  | ⟨.Binary .Lt lhs ⟨.SeqLen xs,.MathInt,_⟩,.Bool,_⟩ => do
    return (← Ranges.narrow lhs, ← sequence xs)
  | _ => none

def rowParam (f : Func) (j : Nat) : Bool :=
  decide (j < f.params.length) &&
  (f.locals[j]?).any fun d => match d.ty with
  | .Vec _ | .Array .. | .Slice _ => true
  | _ => false

def guards (f : Func) : Links := fun i j =>
  Ranges.allowed f i && rowParam f j &&
    f.requires.any fun c => clause c.prop == some (i,j)

variable [Goal.Meaning] {b : Spec} {v : Goal.View}

theorem sequenceAt (ok : sequence b = some i) : Goal.mean p v b = v.cur i := by
  unfold sequence at ok
  split at ok <;> try contradiction
  all_goals cases ok; simp only [Goal.mean]

theorem denotes (got : clause b = some (i,j)) :
    (Goal.mean p v b).yes ↔ (v.cur i).num < ((v.cur j).children.length : Int) := by
  unfold clause at got
  split at got <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at got
  obtain ⟨_,slot,_,seq,rfl,rfl⟩ := got
  simp only [Goal.mean,Ranges.scalar slot,sequenceAt seq,Goal.meanBinary,Goal.judgedYes]
  rfl

omit [Goal.Meaning] in
theorem actualLength {w : Full.Value} (ok : w.kind.row = true) :
    (Goal.image w).children.length = w.children.length := by
  obtain ⟨k,xs⟩ := w
  cases k <;> try contradiction
  all_goals simp [Goal.image,Goal.Image.children,Full.Value.children]

theorem entryValid {vs : List Full.Value} (prepared : Calls.prepare p f vs = some s)
    (admits : Goal.Requires p f vs) : Valid s (guards f) := by
  rintro l j x n fact ⟨v,hit,rfl⟩ ⟨w,row,good,len⟩
  simp only [guards,Ranges.allowed,rowParam,Bool.and_eq_true,List.any_eq_true,
    Option.any_eq_true,decide_eq_true_eq,beq_iff_eq] at fact
  obtain ⟨⟨⟨low,decl,fn,_⟩,lt,_⟩,c,mem,ok⟩ := fact
  obtain ⟨rfl,count,_,_,_,shape⟩ := Calls.prepared prepared
  have bounded := Goal.ranged (Goal.slotHas shape hit fn) rfl
  simp only [Data.inRange,Data.signed,Bool.false_eq_true,if_false,decide_eq_true_eq] at bounded
  have pos := (denotes ok).mp (admits.2 c mem)
  change (Goal.inputs vs l).num < ((Goal.inputs vs j).children.length : Int) at pos
  have num : vs[l]? = some (number x .Usize) :=
    (List.getElem?_append_left (l₂ := List.replicate (f.locals.length - vs.length) Full.empty)
      (count.symm ▸ low)).symm.trans hit
  have list : vs[j]? = some w :=
    (List.getElem?_append_left (l₂ := List.replicate (f.locals.length - vs.length) Full.empty)
      (count.symm ▸ lt)).symm.trans row
  simp only [Goal.inputs,num,list,Option.map_some,Option.getD_some,actualLength good,
    number,Goal.image,Goal.label,List.map_nil,Goal.Image.num,len] at pos
  exact ⟨bounded.1,pos⟩

#print axioms sequenceAt
#print axioms denotes
#print axioms actualLength
#print axioms entryValid
end Makoto.S1.HostReserve.Projected.Lengths
