import HostProjectedRowsResolve

/-! Match a live checked place against a clause of the entry
    function. Use the actual typed word for the lower bound and the
    selected child length for the upper bound. -/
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

variable {st : Static.St} {q : Schema.Place} {row : Full.Row}

def cert (f root : Func) (env : Lengths.Origin) (o : Schema.Operand) (q : Schema.Place) : Bool :=
  match o with
  | .Copy i =>
    f.locals[i]?.isSome && (cut q.proj).isNone &&
      root.requires.any fun c => (parse c.prop).any fun (j,k,xs) =>
        env i == some j && env q.localId == some k && matchesPath env q.proj xs
  | _ => false

theorem width (held : Post.Valid args s env) (base : env q.localId = some j)
    (shape : matchesPath env q.proj xs = true) (whole : cut q.proj = none)
    (hit : rowAt s q = some row) :
    (walk p (Goal.inputs args) xs (Goal.inputs args j)).children.length = row.hi - row.lo := by
  rw [rowAt,whole] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at hit
  obtain ⟨_,_,_,found,_,good,rfl⟩ := hit
  cases q
  rw [valueAt held base shape found,Lengths.actualLength good,Nat.sub_zero]

variable [Goal.Meaning]

theorem bounded {prog : Schema.Program} (checked : cert f root env o q = true)
    (typed : Static.Models p f st s) (held : Post.Valid args s env)
    (admits : Goal.Requires prog root args) : ¬ OutOfRange s o q := by
  cases o <;> try contradiction
  rename_i i
  simp only [cert,Bool.and_eq_true,Option.isSome_iff_exists,Option.isNone_iff_eq_none,
    List.any_eq_true,Option.any_eq_true,Prod.exists,beq_iff_eq] at checked
  obtain ⟨⟨⟨decl,fn⟩,whole⟩,cl,mem,j,k,xs,seen,⟨index,base⟩,steps⟩ := checked
  rintro ⟨y,t,w,read,row,outside⟩
  obtain ⟨rfl,word⟩ := copied read
  have low := Goal.ranged (typed.typed _ _ _ word fn) rfl
  simp only [Data.inRange,Data.signed,Bool.false_eq_true,if_false,decide_eq_true_eq] at low
  have high := (denotes seen).mp (admits.2 cl mem)
  change (Goal.inputs args j).num <
    ((walk prog (Goal.inputs args) xs (Goal.inputs args k)).children.length : Int) at high
  rw [width held base steps whole row,scalar held index word] at high
  simp only [number,Goal.image,Goal.label,List.map_nil,Goal.Image.num] at high
  exact outside ⟨low.1,high⟩

#print axioms width
#print axioms bounded
end Makoto.S1.HostReserve.Projected.Rows
