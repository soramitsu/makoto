import HostProjectedRowsKeys

/-! Advance a logical sequence read and the actual ticket resolver
    together. A successful resolution excludes the default branch of
    every index read regardless of the declared fallback value. -/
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

theorem resolveAt (held : Post.Valid args s env) (shape : matchesPath env ps xs = true)
    (hit : Full.resolve s i ps prefix' v = some final) :
    ∃ rest out, final = prefix' ++ rest ∧ Full.get rest v = some out ∧
      walk p (Goal.inputs args) xs (Goal.image v) = Goal.image out := by
  induction ps generalizing xs prefix' v with
  | nil =>
    cases xs with
    | cons => contradiction
    | nil =>
      rw [Full.resolve] at hit
      cases hit
      exact ⟨[],v,(List.append_nil _).symm,Lengths.noPath _,rfl⟩
  | cons proj ps ih =>
    cases xs with
    | nil => cases proj <;> contradiction
    | cons a xs =>
      obtain ⟨j,ty⟩ := a
      cases proj <;> try contradiction
      simp only [matchesPath,Bool.and_eq_true,beq_iff_eq] at shape
      obtain ⟨base,vs⟩ := v
      simp only [Full.resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Static.guarded] at hit
      obtain ⟨_,row,k,index,_,_,child,found,next⟩ := hit
      obtain ⟨rest,out,route,read,same⟩ := ih shape.2 next
      refine ⟨k::rest,out,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using route,?_,?_⟩
      · simpa only [Full.get,found,Option.bind_eq_bind,Option.bind_some] using read
      · rw [walk,numberAt held shape.1 index,atRow row found]
        exact same

theorem valueAt (held : Post.Valid args s env) (root : env i = some j)
    (shape : matchesPath env ps xs = true)
    (hit : locate s ⟨i,ps⟩ = some (v,final,w)) :
    walk p (Goal.inputs args) xs (Goal.inputs args j) = Goal.image w := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,slot,_,path,_,read,rfl,rfl,rfl⟩ := hit
  obtain ⟨rest,out,eq,found,same⟩ := resolveAt (p := p) held shape path
  rw [List.nil_append] at eq
  subst rest
  cases found.symm.trans read
  rw [scalar held root slot]
  exact same

#print axioms resolveAt
#print axioms valueAt
end Makoto.S1.HostReserve.Projected.Rows
