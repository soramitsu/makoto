import HostValueJoin
import HostFlowSequence
import DataGoalStack

/-! An ordinary edge takes two shared roots, an immutable constant and
    an exclusive output root. Liveness comes from the argument reads,
    and the type check of the new frame rules out owners in the four
    byte slices. A shared constant has no caller slot. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def byMutable (slot : Nat) : Policy
  | j,[.Shared ⟨_,[]⟩,.Const _,.Shared ⟨_,[]⟩,.Mut ⟨_,[]⟩] => decide (j = slot)
  | _,_ => false

theorem mutableEdge {slot j : Nat} {xs : List Arg} (ok : byMutable slot j xs = true) :
    j = slot ∧ ∃ a k b d, xs = [.Shared ⟨a,[]⟩,.Const k,.Shared ⟨b,[]⟩,.Mut ⟨d,[]⟩] := by
  unfold byMutable at ok
  split at ok
  · exact ⟨of_decide_eq_true ok,_,_,_,_,rfl⟩
  · contradiction

variable {p : Schema.Program} {g : Func} {s t : Store}
  {vs : List Full.Value} {looks : Calls.Loans} {back : Calls.Targets}
  {xs : List Arg} {a k b d : Nat}

theorem mutableLoans (params : g.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩])
    (given : Calls.lend p (Calls.elems p g) s 0 g.params
      [.Shared ⟨a,[]⟩,.Const k,.Shared ⟨b,[]⟩,.Mut ⟨d,[]⟩] = some (vs,looks,back,t)) :
    looks = [(0,some ⟨a,[]⟩),(1,none),(2,some ⟨b,[]⟩)] ∧ back = [(3,some ⟨d,[]⟩)] := by
  simp only [params,Calls.lend,Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at given
  grind

theorem mutableAdmissible (params : g.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩])
    (slices : ∀ j, j < 4 → ∃ d, g.locals[j]? = some d ∧ d.ty = .Slice (.Int .U8))
    (given : Calls.lend p (Calls.elems p g) s 0 g.params xs = some (vs,looks,back,t))
    (shape : Full.typed p g (Goal.loaded g vs) = true) : Static.Admissible p g vs := by
  letI := Goal.meaning p id
  obtain ⟨count,live⟩ := Goal.lentLive given
  have four : vs.length = 4 := by rw [count,params]; rfl
  have atByte : ∀ (j : Nat) v, vs[j]? = some v → Static.Has p false (.Slice (.Int .U8)) v := by
    intro j v loc
    have inside := (List.getElem?_eq_some_iff.mp loc).choose
    obtain ⟨decl,at',ty⟩ := slices j (by rwa [← four])
    rw [← ty]
    refine Static.complete (Goal.slotHas shape ?_ at') (live v (List.mem_of_getElem? loc))
    simpa only [Goal.loaded,List.getElem?_append_left inside] using loc
  refine ⟨count,?_,live,?_⟩
  · intro j v decl loc at'
    obtain ⟨decl',same,ty⟩ := slices j (by
      rw [← four]
      exact (List.getElem?_eq_some_iff.mp loc).choose)
    rw [at'] at same
    cases same
    rw [ty]
    exact Static.hasFits rfl (atByte j v loc)
  · have empty : vs.flatMap Full.Value.owners = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro v mem
      obtain ⟨j,loc⟩ := List.mem_iff_getElem?.mp mem
      exact Static.freeOwners (copy := false) (n := 2) rfl (atByte j v loc)
    simp [empty]

#print axioms mutableEdge
#print axioms mutableLoans
#print axioms mutableAdmissible
end Makoto.S1.HostLive.StaticFlow.Sequence
