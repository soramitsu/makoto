import HostMutableEnter

/-! The two ordinary calls in the TLS entry. Serve receives a single
    copied mode. Upgrade receives a copied socket and mode, followed by
    a checked shared subrange. The three reads leave the caller intact. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Sequence

def byTls (upgrade serve : Nat) : Policy
  | j,[.Value (.Copy _),.Value (.Copy _),.Shared ⟨_,[.Range _ _]⟩] => decide (j = upgrade)
  | j,[.Value (.Copy _)] => decide (j = serve)
  | _,_ => false

theorem tlsEdge {upgrade serve j : Nat} {xs : List Arg} (ok : byTls upgrade serve j xs = true) :
    (j = upgrade ∧ ∃ fd mode l a b, xs =
      [.Value (.Copy fd),.Value (.Copy mode),.Shared ⟨l,[.Range a b]⟩]) ∨
    (j = serve ∧ ∃ mode, xs = [.Value (.Copy mode)]) := by
  unfold byTls at ok
  split at ok
  · exact .inl ⟨of_decide_eq_true ok,_,_,_,_,_,rfl⟩
  · exact .inr ⟨of_decide_eq_true ok,_,rfl⟩
  · contradiction

variable {p : Schema.Program} {g : Func} {s t : Store}
  {vs : List Full.Value} {looks : Calls.Loans} {back : Calls.Targets}
  {xs : List Arg} {fd m l a b : Nat}

private theorem plainAdmissible
    (plain : ∀ j, j < g.params.length → ∃ d, g.locals[j]? = some d ∧
      Static.free p false 2 d.ty = true ∧ Static.bounded p 64 d.ty = true)
    (given : Calls.lend p (Calls.elems p g) s 0 g.params xs = some (vs,looks,back,t))
    (shape : Full.typed p g (Goal.loaded g vs) = true) : Static.Admissible p g vs := by
  letI := Goal.meaning p id
  obtain ⟨count,live⟩ := Goal.lentLive given
  have present : ∀ (j : Nat) (v : Full.Value) (d : LocalDecl), vs[j]? = some v → g.locals[j]? = some d → Static.Has p false d.ty v := by
    intro j v d loc decl
    have inside := (List.getElem?_eq_some_iff.mp loc).choose
    refine Static.complete (Goal.slotHas shape ?_ decl) (live v (List.mem_of_getElem? loc))
    simpa only [Goal.loaded,List.getElem?_append_left inside] using loc
  refine ⟨count,?_,live,?_⟩
  · intro j v d loc decl
    obtain ⟨_,found,_,bound⟩ := plain j (by rw [← count]; exact (List.getElem?_eq_some_iff.mp loc).choose)
    rw [decl] at found
    cases found
    exact Static.hasFits bound (present j v d loc decl)
  · have empty : vs.flatMap Full.Value.owners = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro v mem
      obtain ⟨j,loc⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨d,decl,free,_⟩ := plain j (by rw [← count]; exact (List.getElem?_eq_some_iff.mp loc).choose)
      exact Static.freeOwners free (present j v d loc decl)
    simp [empty]

theorem upgradeAdmissible (params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩])
    (socket : ∃ d, g.locals[0]? = some d ∧ d.ty = .Int .I64)
    (mode : ∃ d, g.locals[1]? = some d ∧ d.ty = .Int .U8)
    (slice : ∃ d, g.locals[2]? = some d ∧ d.ty = .Slice (.Int .U8))
    (given : Calls.lend p (Calls.elems p g) s 0 g.params xs = some (vs,looks,back,t))
    (shape : Full.typed p g (Goal.loaded g vs) = true) : Static.Admissible p g vs := by
  apply plainAdmissible _ given shape
  intro j lim
  simp only [params,List.length_cons,List.length_nil] at lim
  match j with
  | 0 => obtain ⟨d,ok,ty⟩ := socket; exact ⟨d,ok,by rw [ty]; rfl,by rw [ty]; rfl⟩
  | 1 => obtain ⟨d,ok,ty⟩ := mode; exact ⟨d,ok,by rw [ty]; rfl,by rw [ty]; rfl⟩
  | 2 => obtain ⟨d,ok,ty⟩ := slice; exact ⟨d,ok,by rw [ty]; rfl,by rw [ty]; rfl⟩
  | _+3 => omega

theorem serveAdmissible (params : g.params = [⟨0,.Value⟩])
    (mode : ∃ d, g.locals[0]? = some d ∧ d.ty = .Int .U8)
    (given : Calls.lend p (Calls.elems p g) s 0 g.params xs = some (vs,looks,back,t))
    (shape : Full.typed p g (Goal.loaded g vs) = true) : Static.Admissible p g vs := by
  apply plainAdmissible _ given shape
  intro j lim
  simp only [params,List.length_cons,List.length_nil] at lim
  obtain rfl : j = 0 := by omega
  obtain ⟨d,ok,ty⟩ := mode
  exact ⟨d,ok,by rw [ty]; rfl,by rw [ty]; rfl⟩

theorem upgradeReads (params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩])
    (given : Calls.lend p (Calls.elems p g) s 0 g.params
      [.Value (.Copy fd),.Value (.Copy m),.Shared ⟨l,[.Range a b]⟩] = some (vs,looks,back,t)) :
    looks = [(2,some ⟨l,[.Range a b]⟩)] ∧ back = [] ∧ t = s ∧
      ∃ x y z, vs = [x,y,z] ∧ readOperand s (.Copy fd) = some (x,s) ∧
        readOperand s (.Copy m) = some (y,s) ∧
        Full.view s ⟨l,[.Range a b]⟩ (Calls.elems p g 2) = some z := by
  letI := Goal.meaning p id
  simp only [params,Calls.lend,Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at given
  obtain ⟨_,_,_,_,⟨_,_,one,rfl,rfl,rfl,rfl⟩,_,_,_,_,⟨_,_,_,_,⟨_,_,two,rfl,rfl,rfl,rfl⟩,rest⟩,_⟩ := given
  have e1 := Goal.stayed rfl one
  have e2 := Goal.stayed rfl two
  grind

theorem upgradeLoans (params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩])
    (given : Calls.lend p (Calls.elems p g) s 0 g.params
      [.Value (.Copy fd),.Value (.Copy m),.Shared ⟨l,[.Range a b]⟩] = some (vs,looks,back,t)) :
    looks = [(2,some ⟨l,[.Range a b]⟩)] ∧ back = [] ∧ t = s := by
  obtain ⟨same,none,eq,_⟩ := upgradeReads params given
  exact ⟨same,none,eq⟩

theorem serveLoans (params : g.params = [⟨0,.Value⟩])
    (given : Calls.lend p (Calls.elems p g) s 0 g.params
      [.Value (.Copy m)] = some (vs,looks,back,t)) :
    looks = [] ∧ back = [] ∧ t = s := by
  simp only [params,Calls.lend,Calls.pass,Full.readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at given
  grind

end Sequence
namespace Wrapper

variable [Meaning] {p : Schema.Program} {f g : Func} {s t : Store}
  {args vs : List Full.Value} {looks : Calls.Loans} {back : Calls.Targets}
  {fd m l a b site dst i : Nat} {sp : Schema.Span} {tail : Block} {R : Store → Prop}

private theorem copied {j k n : Nat} {σ : Sym} {ρ : Valuation} {x : Full.Value} {term : Term}
    (sim : Sim p f ρ σ.cur s) (old : σ.low n = true)
    (passed : HostQuestions.pass p f σ g k .Value (.Value (.Copy j)) = some term)
    (read : readOperand s (.Copy j) = some (x,s)) :
    term.val p ρ = image x ∧ term.low n = true := by
  simp only [HostQuestions.pass,Goal.passes,Option.bind_eq_bind,Option.bind_eq_some_iff] at passed
  obtain ⟨_,_,known⟩ := passed
  obtain ⟨seen,live⟩ := readSees sim known .refl read
  exact ⟨seesImage seen live,operandLow old known⟩

/-- The ordinary symbolic walk represents the two copied inputs, while
    the shared range uses the checked range input rule. No operand moves
    and no mutable input requires a symbolic destination. -/
theorem upgradeCall
    (left : Pending p f args
      (⟨.Call (some dst) (.Fn i)
        [.Value (.Copy fd),.Value (.Copy m),.Shared ⟨l,[.Range a b]⟩] [],site,sp⟩::tail) s R)
    (atSlot : p.fns[i]? = some g) (ordinary : g.intrinsic = none)
    (params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Ref⟩])
    (socket : ∃ d, g.locals[0]? = some d ∧ d.ty = .Int .I64)
    (mode : ∃ d, g.locals[1]? = some d ∧ d.ty = .Int .U8)
    (slice : ∃ d, g.locals[2]? = some d ∧ d.ty = .Slice (.Int .U8))
    (given : Calls.lend p (Calls.elems p g) s 0 g.params
      [.Value (.Copy fd),.Value (.Copy m),.Shared ⟨l,[.Range a b]⟩] = some (vs,looks,back,t)) :
    Goal.Requires p g vs ∧ ∀ v r u, Static.Has p false g.ret v →
      Goal.Promises p g vs r v → Goal.Delivered back t r (some dst) v u →
      Full.typed p f u = true → Pending p f args tail u R := by
  obtain ⟨_,rfl,rfl,x,y,z,rfl,readX,readY,readZ⟩ := Sequence.upgradeReads params given
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,step,good,model,_,done⟩ := left.headStep
  obtain ⟨old,_,ts,ins,reply⟩ := ordinaryReply atSlot ordinary step
  simp only [params,HostQuestions.inputs,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ins
  obtain ⟨tx,sx,_,⟨ty,sy,_,⟨tz,sz,rfl⟩,rfl⟩,rfl⟩ := ins
  have one := copied model.sim old sx readX
  have two := copied model.sim old sy readY
  obtain ⟨_,slot,tyEq⟩ := slice
  have asSlice : Calls.elems p g 2 = true := by rw [Calls.elems,slot,Option.any_some,tyEq]; rfl
  rw [asSlice] at readZ
  obtain ⟨value,low,short⟩ := HostQuestions.rangeInput model.sim old sz readZ
  have ro : ∀ j, exclusive g j = false := by
    intro j
    match j with
    | 0 | 1 | 2 | _+3 => simp [exclusive,params]
  have within : Within p g [x,y,z] := by
    intro j v d ty present decl eq
    match j with
    | 0 => obtain ⟨_,at',t⟩ := socket; rw [decl] at at'; cases at'; rw [t] at eq; contradiction
    | 1 => obtain ⟨_,at',t⟩ := mode; rw [decl] at at'; cases at'; rw [t] at eq; contradiction
    | 2 => simp at present; subst v; exact short _ _ decl eq
    | _+3 => simp at present
  have shown : ∀ (j : Nat) (a : Term) (v : Full.Value), [tx,ty,tz][j]? = some a →
      [x,y,z][j]? = some v → a.val p ρ = image v ∧ a.low n = true := by
    intro j a v atTerm atVal
    match j with
    | 0 => simp at atTerm atVal; subst a v; exact one
    | 1 => simp at atTerm atVal; subst a v; exact two
    | 2 => simp at atTerm atVal; subst a v; exact ⟨value,low⟩
    | _+3 => simp at atTerm
  -- The argument terms have already been read. Only exclusivity and
  -- movement of caller locals depend on the operands in replyUsing.
  change replyUsing p f entry (some [tx,ty,tz]) site n vers σ (some dst) g [] [] = some o at reply
  obtain ⟨pre,post⟩ := HostQuestions.loanReply model old reply good ro rfl rfl within rfl shown
  refine ⟨pre,?_⟩
  intro v r u fit promises delivered shape
  obtain ⟨τ,ρ',next,same,after⟩ := post v r u fit promises delivered shape
  exact done τ next u ρ' same after

end Wrapper

#print axioms Sequence.tlsEdge
#print axioms Sequence.upgradeLoans
#print axioms Sequence.serveLoans
#print axioms Sequence.upgradeAdmissible
#print axioms Sequence.serveAdmissible
#print axioms Wrapper.upgradeCall
end Makoto.S1.HostLive.StaticFlow
