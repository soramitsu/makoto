import HostMutableEnter
import HostCredentialTyped

/-! An upgrade call borrows a constant key and lends one complete
    output buffer. Its return target is the output root only. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def byCredential (slot : Nat) : Policy
  | j,[.Const _,.Mut ⟨_,[]⟩] => decide (j = slot)
  | _,_ => false

theorem credentialEdge {slot j : Nat} {xs : List Arg} (ok : byCredential slot j xs = true) :
    j = slot ∧ ∃ k d, xs = [.Const k,.Mut ⟨d,[]⟩] := by
  unfold byCredential at ok
  split at ok
  · exact ⟨of_decide_eq_true ok,_,_,rfl⟩
  · contradiction

variable {p : Schema.Program} {g : Func} {s t : Store}
  {vs : List Full.Value} {looks : Calls.Loans} {back : Calls.Targets}
  {xs : List Arg} {k d : Nat}

theorem credentialSlices (decl : Credential.declared g = true) :
    ∀ j, j < 2 → ∃ u, g.locals[j]? = some u ∧ u.ty = .Slice (.Int .U8) := by
  unfold Credential.declared at decl
  obtain ⟨_,_,_,_,_,_,a,b,_⟩ := decide_eq_true_eq.mp decl
  intro j lt
  match j with
  | 0 => exact Option.map_eq_some_iff.mp a
  | 1 => exact Option.map_eq_some_iff.mp b
  | _+2 => omega

theorem credentialLoans (params : g.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩])
    (given : Calls.lend p (Calls.elems p g) s 0 g.params
      [.Const k,.Mut ⟨d,[]⟩] = some (vs,looks,back,t)) :
    looks = [(0,none)] ∧ back = [(1,some ⟨d,[]⟩)] := by
  simp only [params,Calls.lend,Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at given
  grind

theorem byteSliceAdmissible
    (slices : ∀ j, j < g.params.length → ∃ u, g.locals[j]? = some u ∧ u.ty = .Slice (.Int .U8))
    (given : Calls.lend p (Calls.elems p g) s 0 g.params xs = some (vs,looks,back,t))
    (shape : Full.typed p g (Goal.loaded g vs) = true) : Static.Admissible p g vs := by
  letI := Goal.meaning p id
  obtain ⟨count,live⟩ := Goal.lentLive given
  have present : ∀ (j : Nat) (v : Full.Value), vs[j]? = some v → ∃ u : LocalDecl, g.locals[j]? = some u ∧
      u.ty = .Slice (.Int .U8) ∧ Static.Has p false (.Slice (.Int .U8)) v := by
    intro j v loc
    have inside := (List.getElem?_eq_some_iff.mp loc).choose
    obtain ⟨decl,at',ty⟩ := slices j (by rwa [← count])
    refine ⟨decl,at',ty,?_⟩
    rw [← ty]
    refine Static.complete (Goal.slotHas shape ?_ at') (live v (List.mem_of_getElem? loc))
    simpa only [Goal.loaded,List.getElem?_append_left inside] using loc
  refine ⟨count,?_,live,?_⟩
  · intro j v decl loc at'
    obtain ⟨decl',same,ty,typed⟩ := present j v loc
    rw [at'] at same
    cases same
    rw [ty]
    exact Static.hasFits rfl typed
  · have empty : vs.flatMap Full.Value.owners = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro v mem
      obtain ⟨j,loc⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_,_,_,typed⟩ := present j v loc
      exact Static.freeOwners (copy := false) (n := 2) rfl typed
    simp [empty]

theorem credentialAdmissible (params : g.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩])
    (slices : ∀ j, j < 2 → ∃ u, g.locals[j]? = some u ∧ u.ty = .Slice (.Int .U8))
    (given : Calls.lend p (Calls.elems p g) s 0 g.params xs = some (vs,looks,back,t))
    (shape : Full.typed p g (Goal.loaded g vs) = true) : Static.Admissible p g vs :=
  byteSliceAdmissible (by simpa only [params,List.length_cons,List.length_nil] using slices) given shape

#print axioms credentialEdge
#print axioms credentialSlices
#print axioms credentialLoans
#print axioms credentialAdmissible
end Makoto.S1.HostLive.StaticFlow.Sequence
