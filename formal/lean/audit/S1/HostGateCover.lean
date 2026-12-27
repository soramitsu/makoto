import HostCryptoCover

/-! Only draw and the entry may diverge. Safety applies at every budget,
    including those two declarations. The other bodies also need a
    uniform bound before the input, observation and world are fixed. -/
namespace Makoto.S1.HostLive.StaticFlow.GateCover
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {i : Nat} {f : Func}

structure Header (p : Schema.Program) (i : Nat) (modName name : String)
    (out : Schema.Ty) (effects : List Schema.Effect) (diverges test exposed : Bool)
    (f : Func) : Prop where
  fn : p.fns[i]? = some f
  body : f.body.isSome = true
  ordinary : f.intrinsic = none
  moduleName : f.name.modName = modName
  named : f.name.name = name
  ret : f.ret = out
  effects : f.effects = effects
  divergence : f.mayDiverge = diverges
  testing : f.test = test
  visible : f.isPublic = exposed
  requires : f.requires = []
  direct : SignRows.directContract f = true

structure Nullary (p : Schema.Program) (i : Nat) (name : String) (out : Schema.Ty)
    (effects : List Schema.Effect) (diverges test : Bool) (f : Func)
    extends Header p i "main" name out effects diverges test false f where
  params : f.params = []
  ensures : f.ensures = []

structure Predicate (p : Schema.Program) (f : Func)
    extends Header p 8 "selection" "accepts" .Bool [] false false true f where
  params : f.params = [⟨0,.Value⟩]
  input : ∃ d, f.locals[0]? = some d ∧ d.ty = .Int .U8
  ensures : f.ensures.length = 1

structure Cover (p : Schema.Program) : Prop where
  package : p.package = "gate"
  entry : p.entry = some 6
  draw : ∃ f, Nullary p 5 "draw" (.Int .U8) [.Rand] true false f
  main : ∃ f, Nullary p 6 "main" (.Int .U8) [.Io,.Rand] true false f
  test : ∃ f, Nullary p 7 "nothing_to_test_without_the_host" .Unit [] false true f
  accepts : ∃ f, Predicate p f
  bodies : ∀ i f code, p.fns[i]? = some f → f.body = some code → i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8

private def header (modName name : String) (out : Schema.Ty) (effects : List Schema.Effect)
    (diverges test exposed : Bool) (f : Func) : Bool :=
  f.body.isSome && f.intrinsic.isNone &&
    decide (f.name.modName = modName ∧ f.name.name = name ∧ f.ret = out ∧ f.effects = effects ∧
      f.mayDiverge = diverges ∧ f.test = test ∧ f.isPublic = exposed) &&
    f.requires.isEmpty && SignRows.directContract f

private def nullary (name : String) (out : Schema.Ty) (effects : List Schema.Effect)
    (diverges test : Bool) (f : Func) :=
  header "main" name out effects diverges test false f && f.params.isEmpty && f.ensures.isEmpty

private def predicate (f : Func) :=
  header "selection" "accepts" .Bool [] false false true f &&
    (match f.params with | [⟨0,.Value⟩] => true | _ => false) &&
    (f.locals[0]?.any fun d => decide (d.ty = .Int .U8)) && f.ensures.length == 1

def verify (p : Schema.Program) : Bool :=
  p.package == "gate" && p.entry == some 6 &&
    p.fns[5]?.any (nullary "draw" (.Int .U8) [.Rand] true false) &&
    p.fns[6]?.any (nullary "main" (.Int .U8) [.Io,.Rand] true false) &&
    p.fns[7]?.any (nullary "nothing_to_test_without_the_host" .Unit [] false true) &&
    p.fns[8]?.any predicate &&
    p.fns.zipIdx.all fun (f,i) => f.body.isNone || i == 5 || i == 6 || i == 7 || i == 8

private theorem declared {modName name : String} {out : Schema.Ty} {effects : List Schema.Effect}
    {diverges test exposed : Bool} (fn : p.fns[i]? = some f)
    (ok : header modName name out effects diverges test exposed f = true) :
    Header p i modName name out effects diverges test exposed f := by
  simp only [header,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨body,ordinary⟩,moduleName,named,ret,fx,div,testing,visible⟩,pre⟩,direct⟩ := ok
  exact ⟨fn,body,ordinary,moduleName,named,ret,fx,div,testing,visible,pre,direct⟩

private theorem emptyArgs {name : String} {out : Schema.Ty} {effects : List Schema.Effect}
    {diverges test : Bool} (ok : p.fns[i]?.any (nullary name out effects diverges test) = true) :
    ∃ f, Nullary p i name out effects diverges test f := by
  simp only [Option.any_eq_true,nullary,Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨g,fn,⟨⟨h,params⟩,post⟩⟩ := ok
  exact ⟨g,declared fn h,params,post⟩

theorem verified (ok : verify p = true) : Cover p := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pkg,entry⟩,a⟩,b⟩,c⟩,d⟩,all⟩ := ok
  refine ⟨pkg,entry,emptyArgs a,emptyArgs b,emptyArgs c,?_,?_⟩
  · simp only [Option.any_eq_true,predicate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at d
    obtain ⟨g,fn,⟨⟨⟨h,mode⟩,ty⟩,post⟩⟩ := d
    refine ⟨g,declared fn h,?_,ty,post⟩
    split at mode <;> first | assumption | contradiction
  · intro i f code fn body
    have covered := List.all_eq_true.mp all (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr fn)
    simpa [body,or_assoc] using covered

theorem Cover.ordinary (cover : Cover p) (j : Nat) (g : Func) (code : Block)
    (fn : p.fns[j]? = some g) (body : g.body = some code) : g.intrinsic = none := by
  rcases cover.bodies j g code fn body with rfl | rfl | rfl | rfl
  · obtain ⟨_,h⟩ := cover.draw; rw [h.fn] at fn; cases fn; exact h.ordinary
  · obtain ⟨_,h⟩ := cover.main; rw [h.fn] at fn; cases fn; exact h.ordinary
  · obtain ⟨_,h⟩ := cover.test; rw [h.fn] at fn; cases fn; exact h.ordinary
  · obtain ⟨_,h⟩ := cover.accepts; rw [h.fn] at fn; cases fn; exact h.ordinary

variable [Meaning]

abbrev spec := CryptoCover.spec

def Result (p : Schema.Program) (i : Nat) : Prop :=
  ∀ f code, p.fns[i]? = some f → f.body = some code → ∀ args,
    Static.Admissible p f args → Goal.Requires p f args →
    ∃ depth steps fuel : Nat, 0 < depth ∧ ∀ input obs w (b : Raw.Budget), 0 < b.depth →
      ∀ (limit : Bool) (n : Nat),
        (limit = false → f.mayDiverge = false ∧ depth ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n) →
        Machine.VC.satisfies p i args input obs w b n limit (Sequence.promises args)

def Uniform (p : Schema.Program) : Prop := ∀ i, Result p i

theorem ofTotal (total : CryptoCover.Result p i) : Result p i := by
  intro g code fn body args good pre
  obtain ⟨d,s,n,pos,run⟩ := total g code fn body args good pre
  exact ⟨d,s,n,pos,fun input obs w b depth limit k time =>
    run input obs w b depth limit k (fun no => (time no).2)⟩

theorem ofSafety (diverges : ∀ g, p.fns[i]? = some g → g.mayDiverge = true)
    (safe : ∀ g code, p.fns[i]? = some g → g.body = some code → ∀ args,
      Static.Admissible p g args → Goal.Requires p g args →
      ∀ input obs w (b : Raw.Budget), 0 < b.depth → ∀ n,
        Machine.VC.satisfies p i args input obs w b n true (Sequence.promises args)) : Result p i := by
  intro g code fn body args good pre
  refine ⟨1,0,0,by decide,?_⟩
  intro input obs w b depth limit n enough
  cases limit with
  | false => exact Bool.noConfusion ((diverges g fn).symm.trans (enough rfl).1)
  | true => exact safe g code fn body args good pre input obs w b depth n

theorem Uniform.whole (ok : Uniform p) : Machine.VC.whole Machine.VC.satisfies p spec := by
  intro i g code fn body args legal input obs w
  obtain ⟨d,s,n,pos,run⟩ := ok i g code fn body args legal.1 legal.2
  refine ⟨fun b room k => run input obs w b room true k (by simp),?_⟩
  intro finite
  exact ⟨d,s,n,pos,fun b depth steps k fuel =>
    run input obs w b (Nat.lt_of_lt_of_le pos depth) false k (fun _ => ⟨finite,depth,steps,fuel⟩)⟩

theorem certified (cover : Cover p) (five : Result p 5) (six : Result p 6)
    (seven : Result p 7) (eight : Result p 8) : Uniform p := by
  intro i f code fn body
  rcases cover.bodies i f code fn body with rfl | rfl | rfl | rfl
  · exact five f code fn body
  · exact six f code fn body
  · exact seven f code fn body
  · exact eight f code fn body

#print axioms certified
#print axioms Uniform.whole
end Makoto.S1.HostLive.StaticFlow.GateCover
