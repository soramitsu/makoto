import HostProjectedRowsRelease
import HostProjectedLengthInputs

/-! The executable admission test requires every subscript to
    exist. It cannot accept by reading the default element of an
    empty or short row. -/
namespace Makoto.S1.HostReserve.Projected.Rows
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env : Lengths.Origin}
variable {xs : Steps} {u y : Goal.Image}

def read (args : List Full.Value) : Steps → Goal.Image → Option Goal.Image
  | [],u => some u
  | (i,_)::xs,u => do
    let .node (.number x .Usize) [] ← args[i]? | none
    guard (0 ≤ x)
    read args xs (← u.children[x.toNat]?)

theorem reads (ok : read args xs u = some y) :
    walk p (Goal.inputs args) xs u = y := by
  induction xs generalizing u with
  | nil => exact Option.some.inj ok
  | cons a xs ih =>
    obtain ⟨i,ty⟩ := a
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,slot,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i x
    simp only [Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,lo,_,atIndex,later⟩ := ok
    rw [walk]
    have num : (Goal.inputs args i).num = x := by
      simp [Goal.inputs,slot,Goal.image,Goal.label,Goal.Image.num]
    rw [num,Goal.nth,if_pos lo,atIndex,Option.getD_some]
    exact ih later

def matchesClause (f : Func) (args : List Full.Value) (cl : Clause) :=
  ((Ranges.clause cl.prop).any fun (i,k) => Ranges.allowed f i && Lengths.bound args i k) ||
    ((parse cl.prop).any fun (i,j,xs) =>
      Ranges.allowed f i && Lengths.rowParam f j &&
      (read args xs (Goal.inputs args j)).any fun w => Lengths.bound args i w.children.length)

def test (p : Schema.Program) (f : Func) (args : List Full.Value) :=
  Lengths.within p f args && f.requires.all (matchesClause f args)

theorem requires [Goal.Meaning] (ok : test p f args = true) :
    Goal.Requires p f args := by
  obtain ⟨lens,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Lengths.sizes lens,?_⟩
  intro cl mem
  have pass := List.all_eq_true.mp all cl mem
  simp only [matchesClause,Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true,Prod.exists] at pass
  rcases pass with ⟨i,k,parsed,_,small⟩ | ⟨i,j,xs,parsed,_,y,hit,small⟩
  · exact (Ranges.denotes parsed).mpr (Lengths.smaller small)
  apply (denotes parsed).mpr
  change (Goal.inputs args i).num <
    ((walk p (Goal.inputs args) xs (Goal.inputs args j)).children.length : Int)
  rw [reads hit]
  exact Lengths.smaller small

#print axioms reads
#print axioms requires
end Makoto.S1.HostReserve.Projected.Rows
