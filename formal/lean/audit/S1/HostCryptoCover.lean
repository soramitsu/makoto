import HostSignWrapper

/-! The body table is closed at the decoded entry. The source domain
    includes the wrapper's precondition on the message slice. -/
namespace Makoto.S1.HostLive.StaticFlow.CryptoCover
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {i : Nat}

structure Header (p : Schema.Program) (i : Nat) (name : String) (count : Nat) (f : Func) : Prop where
  fn : p.fns[i]? = some f
  body : f.body.isSome = true
  ordinary : f.intrinsic = none
  moduleName : f.name.modName = "main"
  named : f.name.name = name
  finite : f.mayDiverge = false
  ensures : f.ensures.length = count
  direct : SignRows.directContract f = true

structure Nullary (p : Schema.Program) (i : Nat) (name : String) (count : Nat) (f : Func)
    extends Header p i name count f where
  params : f.params = []
  requires : f.requires = []
  ret : f.ret = .Int .U8

structure Prefix (p : Schema.Program) (f : Func) extends Header p 7 "sign_prefix" 4 f where
  params : f.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩]
  slices : ∀ j, j < 4 → ∃ d, f.locals[j]? = some d ∧ d.ty = .Slice (.Int .U8)
  requires : f.requires.length = 1
  ret : f.ret = .Int .I64

structure Cover (p : Schema.Program) : Prop where
  entry : p.entry = some 8
  vectors : ∃ f, Nullary p 5 "vectors" 1 f
  sign : ∃ f, Nullary p 6 "sign" 1 f
  signPrefix : ∃ f, Prefix p f
  main : ∃ f, Nullary p 8 "main" 0 f
  bodies : ∀ i f code, p.fns[i]? = some f → f.body = some code →
    i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8

private def header (f : Func) (name : String) (count : Nat) : Bool :=
  f.body.isSome && f.intrinsic.isNone && f.name.modName == "main" &&
    f.name.name == name && !f.mayDiverge && f.ensures.length == count && SignRows.directContract f

private def emptyArgs (name : String) (count : Nat) (f : Func) : Bool :=
  header f name count && f.params.isEmpty && f.requires.isEmpty && decide (f.ret = .Int .U8)

private def slices (f : Func) : Bool :=
  header f "sign_prefix" 4 &&
    (match f.params with | [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩] => true | _ => false) &&
    ((List.range 4).all fun j => f.locals[j]?.any fun d => decide (d.ty = .Slice (.Int .U8))) &&
    f.requires.length == 1 && decide (f.ret = .Int .I64)

def verify (p : Schema.Program) : Bool :=
  p.entry == some 8 && p.fns[5]?.any (emptyArgs "vectors" 1) &&
    p.fns[6]?.any (emptyArgs "sign" 1) && p.fns[7]?.any slices &&
    p.fns[8]?.any (emptyArgs "main" 0) &&
    p.fns.zipIdx.all fun (f,i) => f.body.isNone || i == 5 || i == 6 || i == 7 || i == 8

private theorem declared {name : String} {count : Nat} {f : Func}
    (fn : p.fns[i]? = some f) (ok : header f name count = true) : Header p i name count f := by
  simp only [header,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨body,ordinary⟩,moduleName⟩,named⟩,finite⟩,ensures⟩,direct⟩ := ok
  exact ⟨fn,body,ordinary,moduleName,named,finite,ensures,direct⟩

private theorem nullary {name : String} {count : Nat}
    (ok : p.fns[i]?.any (emptyArgs name count) = true) : ∃ f, Nullary p i name count f := by
  simp only [Option.any_eq_true,emptyArgs,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at ok
  obtain ⟨f,fn,⟨⟨h,params⟩,requires⟩,ret⟩ := ok
  exact ⟨f,declared fn h,params,requires,ret⟩

theorem verified (ok : verify p = true) : Cover p := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨entry,vectors⟩,sign⟩,wrapper⟩,main⟩,all⟩ := ok
  refine ⟨entry,nullary vectors,nullary sign,?_,nullary main,?_⟩
  · simp only [Option.any_eq_true,slices,Bool.and_eq_true,List.all_eq_true,List.mem_range,
      decide_eq_true_eq,beq_iff_eq] at wrapper
    obtain ⟨f,fn,⟨⟨⟨h,mode⟩,locals⟩,requires⟩,ret⟩ := wrapper
    refine ⟨f,declared fn h,?_,locals,requires,ret⟩
    split at mode <;> first | assumption | contradiction
  · intro i f code atSlot body
    have covered := List.all_eq_true.mp all (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atSlot)
    simpa [body,or_assoc] using covered

variable [Meaning]

def spec : Specification where
  legal p f args := Static.Admissible p f args ∧ Goal.Requires p f args
  ensures args _ := Sequence.promises args

def Result (p : Schema.Program) (i : Nat) : Prop :=
  ∀ f code, p.fns[i]? = some f → f.body = some code → ∀ args,
    Static.Admissible p f args → Goal.Requires p f args →
    ∃ depth steps fuel : Nat, 0 < depth ∧ ∀ input obs w (b : Raw.Budget), 0 < b.depth →
      ∀ (limit : Bool) (n : Nat), (limit = false → depth ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n) →
        Machine.VC.satisfies p i args input obs w b n limit (Sequence.promises args)

def Uniform (p : Schema.Program) : Prop := ∀ i, Result p i

theorem Uniform.whole (ok : Uniform p) : Machine.VC.whole Machine.VC.satisfies p spec := by
  intro i f code fn body args legal input obs w
  obtain ⟨depth,steps,fuel,positive,total⟩ := ok i f code fn body args legal.1 legal.2
  refine ⟨fun b room n => total input obs w b room true n (by simp),?_⟩
  intro _
  exact ⟨depth,steps,fuel,positive,fun b d s n time =>
    total input obs w b (Nat.lt_of_lt_of_le positive d) false n (fun _ => ⟨d,s,time⟩)⟩

theorem certified (cover : Cover p) (five : Result p 5) (six : Result p 6)
    (seven : Result p 7) (eight : Result p 8) : Uniform p := by
  intro i f code fn body
  rcases cover.bodies i f code fn body with rfl | rfl | rfl | rfl
  · exact five f code fn body
  · exact six f code fn body
  · exact seven f code fn body
  · exact eight f code fn body

end Makoto.S1.HostLive.StaticFlow.CryptoCover
