import HostIntegerEntry

/-! Close the Files package over the body table in the decoded program.
    The per-function results supply safety and total execution. The table
    alone only checks the domain of this argument and the signatures. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesCover
open Schema Raw Full Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {i : Nat} {args : List Full.Value}
  {P : List Full.Value → Full.Value → Prop} {post : Full.Value → Prop}

structure Header (p : Schema.Program) (i : Nat) (name : String) (f : Func) : Prop where
  fn : p.fns[i]? = some f
  body : f.body.isSome = true
  ordinary : f.intrinsic = none
  moduleName : f.name.modName = "main"
  named : f.name.name = name
  finite : f.mayDiverge = false
  requires : f.requires = []

structure Expected (p : Schema.Program) (f : Func) extends Header p 5 "expected" f where
  params : f.params = [⟨0,.Value⟩]
  byte : ∃ d, f.locals[0]? = some d ∧ d.ty = .Int .U8
  ret : f.ret = .Bool
  ensures : f.ensures.length = 1

structure Nullary (p : Schema.Program) (i : Nat) (name : String) (f : Func)
    extends Header p i name f where
  params : f.params = []
  ret : f.ret = .Int .U8
  ensures : f.ensures = []

structure Cover (p : Schema.Program) : Prop where
  entry : p.entry = some 7
  expected : ∃ f, Expected p f
  files : ∃ f, Nullary p 6 "files" f
  main : ∃ f, Nullary p 7 "main" f
  bodies : ∀ i f code, p.fns[i]? = some f → f.body = some code → i = 5 ∨ i = 6 ∨ i = 7

private def header (f : Func) (name : String) : Bool :=
  f.body.isSome && f.intrinsic.isNone && f.name.modName == "main" &&
    f.name.name == name && !f.mayDiverge && f.requires.isEmpty

private def test (f : Func) : Bool :=
  header f "expected" &&
    (match f.params with | [⟨0,.Value⟩] => true | _ => false) &&
    f.locals[0]?.any (fun d => decide (d.ty = .Int .U8)) &&
    decide (f.ret = .Bool) && f.ensures.length == 1

private def emptyArgs (name : String) (f : Func) : Bool :=
  header f name && f.params.isEmpty && decide (f.ret = .Int .U8) && f.ensures.isEmpty

def verify (p : Schema.Program) : Bool :=
  p.entry == some 7 && p.fns[5]?.any test && p.fns[6]?.any (emptyArgs "files") &&
    p.fns[7]?.any (emptyArgs "main") &&
    p.fns.zipIdx.all fun (f,i) => f.body.isNone || i == 5 || i == 6 || i == 7

private theorem declared {name : String} {f : Func}
    (fn : p.fns[i]? = some f) (ok : header f name = true) : Header p i name f := by
  simp only [header,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,
    Bool.not_eq_true',List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨body,ordinary⟩,moduleName⟩,named⟩,finite⟩,requires⟩ := ok
  exact ⟨fn,body,ordinary,moduleName,named,finite,requires⟩

private theorem nullary {name : String}
    (ok : p.fns[i]?.any (emptyArgs name) = true) : ∃ f, Nullary p i name f := by
  simp only [Option.any_eq_true,emptyArgs,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at ok
  obtain ⟨f,fn,⟨⟨h,params⟩,ret⟩,ensures⟩ := ok
  exact ⟨f,declared fn h,params,ret,ensures⟩

theorem verified (ok : verify p = true) : Cover p := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨entry,tested⟩,files⟩,main⟩,all⟩ := ok
  refine ⟨entry,?_,nullary files,nullary main,?_⟩
  · simp only [Option.any_eq_true,test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at tested
    obtain ⟨f,fn,⟨⟨⟨h,mode⟩,byte⟩,ret⟩,ensures⟩ := tested
    refine ⟨f,declared fn h,?_,byte,ret,ensures⟩
    split at mode <;> first | assumption | contradiction
  · intro i f code atSlot body
    have covered := List.all_eq_true.mp all (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atSlot)
    simpa [body,or_assoc] using covered

def spec (P : List Full.Value → Full.Value → Prop) : Specification where
  legal := Static.Admissible
  ensures args _ _ f _ _ _ v :=
    if f.name.name = "expected" then P args v else IntegerEntry.integer .U8 v

/-- Pick thresholds before choosing an oracle, observation, world or
    reply tape. This order also works at the allocator's fuel cutoff. -/
def Uniform (p : Schema.Program) (S : Specification) : Prop :=
  ∀ i f code, p.fns[i]? = some f → f.body = some code → ∀ args, S.legal p f args →
    ∃ depth steps fuel : Nat, 0 < depth ∧ ∀ input obs w (b : Raw.Budget), 0 < b.depth →
      ∀ (limit : Bool) (n : Nat), (limit = false → depth ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n) →
        satisfies p i args input obs w b n limit (S.ensures args w)

theorem Uniform.whole {S : Specification} (ok : Uniform p S) :
    Machine.VC.whole satisfies p S := by
  intro i f code fn body args legal input obs w
  obtain ⟨depth,steps,fuel,positive,total⟩ := ok i f code fn body args legal
  refine ⟨fun b room n => total input obs w b room true n (by simp),?_⟩
  intro _
  exact ⟨depth,steps,fuel,positive,fun b d s n time =>
    total input obs w b (Nat.lt_of_lt_of_le positive d) false n (fun _ => ⟨d,s,time⟩)⟩

def Runs (p : Schema.Program) (i : Nat) (args : List Full.Value) (post : Full.Value → Prop) :=
  ∃ depth steps fuel : Nat, 0 < depth ∧ ∀ input obs w (b : Raw.Budget), 0 < b.depth →
    ∀ (limit : Bool) (n : Nat), (limit = false → depth ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n) →
      satisfies p i args input obs w b n limit (fun _ _ _ _ _ v => post v)

theorem bounded {depth steps fuel : Nat} (positive : 0 < depth)
    (total : ∀ input obs w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (n : Nat),
      (limit = false → depth ≤ b.depth ∧ steps ≤ b.steps ∧ fuel ≤ n) →
      satisfies p i args input obs w b n limit (fun _ _ _ _ _ v => post v)) :
    Runs p i args post := ⟨depth,steps,fuel,positive,total⟩

theorem certified (cover : Cover p)
    (expected : ∀ f, p.fns[5]? = some f → ∀ args, Static.Admissible p f args →
      Runs p 5 args (P args))
    (files : Runs p 6 [] (IntegerEntry.integer .U8))
    (main : Runs p 7 [] (IntegerEntry.integer .U8)) :
    Uniform p (spec P) := by
  intro i f code fn body args legal
  change Static.Admissible p f args at legal
  have run : Runs p i args (if f.name.name = "expected" then P args else IntegerEntry.integer .U8) := by
    rcases cover.bodies i f code fn body with rfl | rfl | rfl
    · obtain ⟨g,h⟩ := cover.expected
      rw [h.fn] at fn
      cases fn
      simpa [h.named] using expected _ h.fn args legal
    · obtain ⟨g,h⟩ := cover.files
      rw [h.fn] at fn
      cases fn
      have none : args = [] := List.length_eq_zero_iff.mp (by rw [legal.count,h.params]; rfl)
      simpa [h.named,none] using files
    · obtain ⟨g,h⟩ := cover.main
      rw [h.fn] at fn
      cases fn
      have none : args = [] := List.length_eq_zero_iff.mp (by rw [legal.count,h.params]; rfl)
      simpa [h.named,none] using main
  obtain ⟨d,s,fuel,positive,total⟩ := run
  refine ⟨d,s,fuel,positive,?_⟩
  intro input obs w b pos limit n enough
  have weaken : ∀ c m u v,
      (if f.name.name = "expected" then P args else IntegerEntry.integer .U8) v →
        (spec P).ensures args w p f c m u v := by
    intro c m u v
    unfold spec
    dsimp
    split <;> exact id
  exact Wrapper.consequence fn (total input obs w b pos limit n enough) weaken

end Makoto.S1.HostLive.StaticFlow.FilesCover
