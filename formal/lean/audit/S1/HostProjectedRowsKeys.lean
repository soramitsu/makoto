import HostProjectedRowsChain

/-! Relate each checked index to the original input, including
    indices copied through several bounds tickets. -/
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
variable {xs : Steps} {ps : List Schema.Proj} {prefix' final : List Nat}
    {cur : Nat → Goal.Image} {key : Full.Kind} {vs : List Full.Value}

def matchesPath (env : Lengths.Origin) : List Schema.Proj → Steps → Bool
  | [],[] => true
  | .Index d :: ps,(i,_)::xs => env d == some i && matchesPath env ps xs
  | _,_ => false

theorem scalar (held : Post.Valid args s env) (key : env i = some j)
    (slot : s.locals[i]? = some v) : Goal.inputs args j = Goal.image v := by
  have eq := held i j key
  rw [slot,Option.map_some] at eq
  exact (Option.some.inj eq).symm

theorem numberAt (held : Post.Valid args s env) (key : env i = some j)
    (slot : s.nat i = some k) : (Goal.inputs args j).num = (k : Int) := by
  simp only [Store.nat,Option.bind_eq_bind,Option.bind_eq_some_iff] at slot
  obtain ⟨val,pos,hit⟩ := slot
  split at hit <;> try contradiction
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,lo,rfl⟩ := hit
  rw [scalar held key pos,Int.toNat_of_nonneg lo]
  simp [Goal.image,Goal.label,Goal.Image.num]

theorem atRow {dflt : Goal.Image} (row : key.row = true) (slot : vs[i]? = some v) :
    Goal.nth dflt (Goal.image (.node key vs)).children (i : Int) = Goal.image v := by
  cases key <;> try contradiction
  all_goals simp [Goal.nth,Goal.image,Goal.Image.children,slot]

#print axioms scalar
#print axioms numberAt
#print axioms atRow
end Makoto.S1.HostReserve.Projected.Rows
