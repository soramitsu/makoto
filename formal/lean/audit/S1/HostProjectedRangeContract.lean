import HostProjectedRankAll

/-! A selector may be bounded by a real entry precondition. Read
    the clause from the decoded declaration, without trusting a separate
    list of arguments or a claimed range on a temporary. -/
namespace Makoto.S1.HostReserve.Projected.Ranges
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

abbrev Facts := Nat → Nat → Bool

def Valid (s : Store) (facts : Facts) : Prop :=
  ∀ i n x, facts i n = true → s.locals[i]? = some (number x .Usize) →
    0 ≤ x ∧ x < (n : Int)

def narrow : Spec → Option Nat
  | ⟨.Local i,.Int .Usize,_⟩ => some i
  | ⟨.Lift ⟨.Local i,.Int .Usize,_⟩,.MathInt,_⟩ => some i
  | _ => none

def clause : Spec → Option (Nat × Int)
  | ⟨.Binary .Lt lhs ⟨.Int text,_,_⟩,.Bool,_⟩ => do
    return (← narrow lhs, ← text.toInt?)
  | _ => none

def allowed (f : Func) (i : Nat) : Bool :=
  decide (i < f.params.length) &&
  (f.locals[i]?).any fun decl => decide (decl.ty = .Int .Usize)

def initial (f : Func) : Facts := fun i n =>
  allowed f i && f.requires.any fun h => (clause h.prop).any fun (j,k) =>
    i == j && decide (0 < k ∧ k ≤ (n : Int))

variable [Goal.Meaning] {b : Spec} {v : Goal.View} {x : Int}

theorem scalar (got : narrow b = some i) :
    Goal.mean p v b = v.cur i := by
  unfold narrow at got
  split at got <;> try contradiction
  all_goals cases got; simp only [Goal.mean]

theorem denotes (got : clause b = some (i,x)) :
    (Goal.mean p v b).yes ↔ (v.cur i).num < x := by
  unfold clause at got
  split at got <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at got
  obtain ⟨_,slot,_,num,rfl,rfl⟩ := got
  simp only [Goal.mean,scalar slot,num,Option.getD_some,Goal.meanBinary,Goal.judgedYes]
  rfl

theorem entryValid {vs : List Full.Value} (prepared : Calls.prepare p f vs = some s)
    (admits : Goal.Requires p f vs) : Valid s (initial f) := by
  intro l n x fact hit
  simp only [initial,allowed,Bool.and_eq_true,List.any_eq_true,Option.any_eq_true,
    decide_eq_true_eq,Prod.exists,beq_iff_eq] at fact
  obtain ⟨⟨low,decl,fn,_⟩,cl,mem,j,k,got,rfl,pos,le⟩ := fact
  obtain ⟨rfl,count,_,_,_,shape⟩ := Calls.prepared prepared
  have bounded := Goal.ranged (Goal.slotHas shape hit fn) rfl
  simp only [Data.inRange,Data.signed,Bool.false_eq_true,if_false,decide_eq_true_eq] at bounded
  have read : vs[l]? = some (number x .Usize) :=
    (List.getElem?_append_left (l₂ := List.replicate (f.locals.length - vs.length) Full.empty)
      (count.symm ▸ low)).symm.trans hit
  have h := (denotes got).mp (admits.2 cl mem)
  change (Goal.inputs vs l).num < k at h
  simp only [Goal.inputs,read,Option.map_some,Option.getD_some,Goal.image,number,
    Goal.label,List.map_nil,Goal.Image.num] at h
  exact ⟨bounded.1,Int.lt_of_lt_of_le h le⟩

#print axioms scalar
#print axioms denotes
#print axioms entryValid
end Makoto.S1.HostReserve.Projected.Ranges
