import HostProjectedLengthAll

/-! Executable input checks for either kind of comparison,
    including the slice-size premise of the logical entry contract. -/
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

def within (p : Schema.Program) (f : Func) (vs : List Full.Value) : Bool :=
  vs.zipIdx.all fun (v,i) =>
    (f.locals[i]?).any fun d => match d.ty with
    | .Slice ty => decide (v.children.length ≤ Goal.most p ty)
    | _ => true

def bound (vs : List Full.Value) (i : Nat) (k : Int) : Bool :=
  (vs[i]?).any fun v => match v with
  | .node (.number x .Usize) [] => decide (0 ≤ x ∧ x < k)
  | _ => false

def meets (f : Func) (vs : List Full.Value) (h : Clause) : Bool :=
  ((Ranges.clause h.prop).any fun (i,k) => Ranges.allowed f i && bound vs i k) ||
  ((clause h.prop).any fun (i,j) =>
    Ranges.allowed f i && rowParam f j &&
    (vs[j]?).any fun v => v.kind.row && bound vs i v.children.length)

def acceptsInputs (p : Schema.Program) (f : Func) (vs : List Full.Value) : Bool :=
  within p f vs && f.requires.all (meets f vs)

variable {vs : List Full.Value}

theorem sizes (ok : within p f vs = true) : Goal.Within p f vs := by
  intro i v d ty hit loc tyEq
  have atSlot := List.all_eq_true.mp ok (v,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  simpa only [loc,Option.any_some,tyEq,decide_eq_true_eq] using atSlot

theorem smaller (ok : bound vs i x = true) : (Goal.inputs vs i).num < x := by
  simp only [bound,Option.any_eq_true] at ok
  obtain ⟨v,read,seen⟩ := ok
  split at seen <;> try contradiction
  simp only [decide_eq_true_eq] at seen
  simp only [Goal.inputs,read,Option.map_some,Option.getD_some,Goal.image,Goal.label,
    List.map_nil,Goal.Image.num]
  exact seen.2

theorem requires [Goal.Meaning] (ok : acceptsInputs p f vs = true) :
    Goal.Requires p f vs := by
  obtain ⟨rows,clauses⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨sizes rows,?_⟩
  intro cl mem
  have pass := List.all_eq_true.mp clauses cl mem
  simp only [meets,Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true,Prod.exists] at pass
  rcases pass with ⟨i,k,parsed,_,small⟩ | ⟨i,j,parsed,_,v,hit,row,small⟩
  · exact (Ranges.denotes parsed).mpr (smaller small)
  apply (denotes parsed).mpr
  change (Goal.inputs vs i).num < ((Goal.inputs vs j).children.length : Int)
  have len : (Goal.inputs vs j).children.length = v.children.length := by
    rw [Goal.inputs,hit]
    exact actualLength row
  rw [len]
  exact smaller small

#print axioms sizes
#print axioms smaller
#print axioms requires
end Makoto.S1.HostReserve.Projected.Lengths
