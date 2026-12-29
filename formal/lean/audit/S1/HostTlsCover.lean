import HostCryptoCover

/-! Check all five TLS body signatures, their shared source contract
    fragment, and the absence of extra bodies. The execution domain is
    the same as for any host package with source preconditions. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsCover
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {i : Nat}

structure Header (p : Schema.Program) (i : Nat) (name : String) (ps : List Param)
    (tys : List Schema.Ty) (out : IntTy) (count : Nat) (f : Func) : Prop where
  fn : p.fns[i]? = some f
  body : f.body.isSome = true
  ordinary : f.intrinsic = none
  moduleName : f.name.modName = "main"
  named : f.name.name = name
  finite : f.mayDiverge = false
  params : f.params = ps
  locals : ∀ (j : Nat) (t : Schema.Ty), tys[j]? = some t → ∃ d : LocalDecl, f.locals[j]? = some d ∧ d.ty = t
  ret : f.ret = .Int out
  requires : f.requires = []
  ensures : f.ensures.length = count
  direct : SignRows.directContract f = true

structure Cover (p : Schema.Program) : Prop where
  package : p.package = "tls"
  entry : p.entry = some 9
  credentialSize : ∃ f, Header p 5 "credential_size" [⟨0,.Value⟩,⟨1,.Value⟩]
    [.Int .I64,.Int .Usize] .I64 4 f
  credential : ∃ f, Header p 6 "credential" [⟨0,.Ref⟩,⟨1,.RefMut⟩]
    [.Slice (.Int .U8),.Slice (.Int .U8)] .I64 1 f
  upgrade : ∃ f, Header p 7 "upgrade" [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩]
    [.Int .I64,.Int .U8,.Slice (.Int .U8)] .I64 1 f
  serve : ∃ f, Header p 8 "serve" [⟨0,.Value⟩] [.Int .U8] .U8 1 f
  main : ∃ f, Header p 9 "main" [] [] .U8 0 f
  bodies : ∀ i f code, p.fns[i]? = some f → f.body = some code →
    i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9

private def pair (q : Param) := (q.localId,q.mode)

private theorem same {xs ys : List Param} (eq : xs.map pair = ys.map pair) : xs = ys := by
  have round (ps : List Param) : (ps.map pair).map (fun q => Param.mk q.1 q.2) = ps := by
    induction ps with
    | nil => rfl
    | cons q ps ih => exact congrArg (q :: ·) ih
  exact (round xs).symm.trans ((congrArg (List.map (fun q => Param.mk q.1 q.2)) eq).trans (round ys))

private def header (name : String) (ps : List Param) (tys : List Schema.Ty) (out : IntTy)
    (count : Nat) (f : Func) : Bool :=
  f.body.isSome && f.intrinsic.isNone && f.name.modName == "main" &&
    f.name.name == name && !f.mayDiverge && decide (f.params.map pair = ps.map pair) &&
    (tys.zipIdx.all fun (t,j) => f.locals[j]?.any fun d => decide (d.ty = t)) &&
    decide (f.ret = .Int out) && f.requires.isEmpty && f.ensures.length == count &&
    SignRows.directContract f

def verify (p : Schema.Program) : Bool :=
  p.package == "tls" && p.entry == some 9 &&
    p.fns[5]?.any (header "credential_size" [⟨0,.Value⟩,⟨1,.Value⟩] [.Int .I64,.Int .Usize] .I64 4) &&
    p.fns[6]?.any (header "credential" [⟨0,.Ref⟩,⟨1,.RefMut⟩]
      [.Slice (.Int .U8),.Slice (.Int .U8)] .I64 1) &&
    p.fns[7]?.any (header "upgrade" [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩]
      [.Int .I64,.Int .U8,.Slice (.Int .U8)] .I64 1) &&
    p.fns[8]?.any (header "serve" [⟨0,.Value⟩] [.Int .U8] .U8 1) &&
    p.fns[9]?.any (header "main" [] [] .U8 0) &&
    p.fns.zipIdx.all fun (f,i) => f.body.isNone || i == 5 || i == 6 || i == 7 || i == 8 || i == 9

private theorem accepted {name : String} {ps : List Param} {tys : List Schema.Ty}
    {out : IntTy} {count : Nat} (ok : p.fns[i]?.any (header name ps tys out count) = true) :
    ∃ f, Header p i name ps tys out count f := by
  simp only [Option.any_eq_true,header,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,
    Bool.not_eq_true',List.isEmpty_iff,decide_eq_true_eq] at ok
  obtain ⟨f,atSlot,⟨⟨⟨⟨⟨⟨⟨⟨⟨body,ordinary⟩,moduleName⟩,named⟩,finite⟩,params⟩,locals⟩,ret⟩,pre⟩,post⟩,direct⟩ := ok
  refine ⟨f,atSlot,body,ordinary,moduleName,named,finite,same params,?_,ret,pre,post,direct⟩
  intro j t lookup
  simpa only [Option.any_eq_true,decide_eq_true_eq] using
    List.all_eq_true.mp locals (t,j) (List.mk_mem_zipIdx_iff_getElem?.mpr lookup)

theorem verified (ok : verify p = true) : Cover p := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨pkg,entry⟩,a⟩,b⟩,c⟩,d⟩,e⟩,all⟩ := ok
  refine ⟨pkg,entry,accepted a,accepted b,accepted c,accepted d,accepted e,?_⟩
  intro i f code atSlot body
  have covered := List.all_eq_true.mp all (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atSlot)
  simpa [body,or_assoc] using covered

theorem Cover.direct (cover : Cover p) {f : Func} {code : Block} (fn : p.fns[i]? = some f)
    (body : f.body = some code) : SignRows.directContract f = true := by
  rcases cover.bodies i f code fn body with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨g,h⟩ := cover.credentialSize; rw [h.fn] at fn; cases fn; exact h.direct
  · obtain ⟨g,h⟩ := cover.credential; rw [h.fn] at fn; cases fn; exact h.direct
  · obtain ⟨g,h⟩ := cover.upgrade; rw [h.fn] at fn; cases fn; exact h.direct
  · obtain ⟨g,h⟩ := cover.serve; rw [h.fn] at fn; cases fn; exact h.direct
  · obtain ⟨g,h⟩ := cover.main; rw [h.fn] at fn; cases fn; exact h.direct

theorem Cover.independent (cover : Cover p) {f : Func} {code : Block} (fn : p.fns[i]? = some f)
    (body : f.body = some code) (M N : Meaning) (args : List Full.Value) (s : Store) (v : Full.Value) :
    (@Goal.Requires M p f args ↔ @Goal.Requires N p f args) ∧
    (@Goal.Promises M p f args s v ↔ @Goal.Promises N p f args s v) := by
  have direct := cover.direct fn body
  exact ⟨⟨SignRows.requires direct,SignRows.requires direct⟩,⟨SignRows.post direct,SignRows.post direct⟩⟩

variable [Meaning]

abbrev Result := CryptoCover.Result
abbrev Uniform := CryptoCover.Uniform
abbrev spec := CryptoCover.spec

theorem Uniform.whole (ok : Uniform p) : Machine.VC.whole Machine.VC.satisfies p spec :=
  CryptoCover.Uniform.whole ok

theorem certified (cover : Cover p) (five : Result p 5) (six : Result p 6)
    (seven : Result p 7) (eight : Result p 8) (nine : Result p 9) : Uniform p := by
  intro i f code fn body
  rcases cover.bodies i f code fn body with rfl | rfl | rfl | rfl | rfl
  · exact five f code fn body
  · exact six f code fn body
  · exact seven f code fn body
  · exact eight f code fn body
  · exact nine f code fn body

#print axioms certified
#print axioms Cover.independent
end Makoto.S1.HostLive.StaticFlow.TlsCover
