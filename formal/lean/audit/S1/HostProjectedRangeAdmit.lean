import HostProjectedRangeAll

/-! An executable entry route for programs whose input contracts
    consist solely of the supported bounds. Reject unknown expressions
    and slice declarations. -/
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

def noSlice (d : LocalDecl) : Bool :=
  match d.ty with
  | .Slice _ => false
  | _ => true

def acceptsInputs (f : Func) (vs : List Full.Value) : Bool :=
  f.locals.all noSlice && f.requires.all fun h =>
    (clause h.prop).any fun (i,k) =>
      allowed f i && (vs[i]?).any fun v =>
        match v with
        | .node (.number x .Usize) [] => decide (0 ≤ x ∧ x < k)
        | _ => false

theorem requires [Goal.Meaning] {vs : List Full.Value} (ok : acceptsInputs f vs = true) :
    Goal.Requires p f vs := by
  simp only [acceptsInputs,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true,Prod.exists] at ok
  obtain ⟨slots,allClauses⟩ := ok
  constructor
  · intro l v d ty _ fn eq
    have pass := slots d (List.mem_of_getElem? fn)
    rw [noSlice,eq] at pass
    contradiction
  · intro cl mem
    obtain ⟨i,k,parsed,_,v,read,good⟩ := allClauses cl mem
    apply (denotes parsed).mpr
    change (Goal.inputs vs i).num < k
    split at good <;> try contradiction
    simp only [decide_eq_true_eq] at good
    simp only [Goal.inputs,read,Option.map_some,Option.getD_some,Goal.image,Goal.label,
      List.map_nil,Goal.Image.num]
    exact good.2

def qualify (bytes : List UInt8) (a : Request obs) (ids : List Nat) (depth n : Nat) :
    Option (Schema.Program × Func × Block × Nat) := do
  let (p,root,code,r) ← verify bytes a.fid ids depth n
  guard (StaticVec.arguments p root a.args).isSome
  guard (acceptsInputs root a.args)
  guard (r ≤ a.fuel ∧ r ≤ a.budget.steps ∧ r < a.budget.depth)
  return (p,root,code,r)

variable {bytes : List UInt8} {code : Block}

theorem accepted (ok : qualify bytes a ids depth n = some (p,root,code,r)) :
    ∀ [Goal.Meaning], Goal.Requires p root a.args ∧
    ∃ ans, entry bytes a = .success ans ∧ ans.history.length ≤ r ∧
      Static.Has p false root.ret ans.value := by
  intro _
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Option.isSome_iff_exists] at ok
  obtain ⟨program,_,_,_,pass,_,⟨s,prepared⟩,_,admitted,_,enough,rfl,rfl,rfl,rfl⟩ := ok
  have h := requires (p := program) admitted
  exact ⟨h,(Ranges.succeeds pass prepared h enough).2⟩

#print axioms requires
#print axioms accepted
end Makoto.S1.HostReserve.Projected.Ranges
