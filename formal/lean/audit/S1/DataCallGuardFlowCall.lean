import DataCallGuardFlowStack

/-! Invalidate results, moves and mutable roots at a call. An ordinary
    invocation saves the remaining inequalities until the first return,
    including a return from within a conditional or a loop. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {routes : Routes} {p : Program} {s t : State} {d e : Change} {i j k h n : Nat}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {a : StmtKind}
    {m : Store} {b : Budget} {f g : Func} {c z : Config Window}
    {pairs : List (Nat × Nat)} {yes no : Block} {positive : Bool}

open Facts (prune)
variable {sites : List Site} {fid : Nat} {u v out : Pairs} {mark : Mark}
    {l : Loop} {phase : Phase} {sp : Spine Window} {w next : Window} {x : Stmt}

theorem invokeNext {body : Block} (all : All p sites)
    (target : p.fns[k]? = some g) (present : g.body = some body)
    (valid : Facts.Valid s.live.store u)
    (ready : Stack p sites c.live.fid routes (prune (dst.toList ++ xs.flatMap claimed) u)
      none c.live.stack)
    (prior : c.saved.length = s.saved.length)
    (ok : call p s dst k xs gs = .ok d) :
    let ev := act machine b c (.call k false false body)
    ev.status = .running → Saved p sites f b ev.state d.data c.saved →
      InvAt p sites f b ev.state d.data := by
  simp only [act]
  split
  · intro running; contradiction
  · intro _ held
    obtain ⟨_,code⟩ := all _ _ _ target present
    refine ⟨entered code,savedCons.mpr ⟨?_,held⟩⟩
    rw [prior]
    intro n y t run back first
    exact ⟨_,none,Facts.restored valid ok run back first,trivial,routes,ready⟩

theorem direct (all : All p sites)
    (target : p.fns[k]? = some g) (valid : Facts.Valid s.live.store u)
    (ready : Stack p sites c.live.fid routes (prune (dst.toList ++ xs.flatMap claimed) u)
      none c.live.stack)
    (prior : c.saved.length = s.saved.length)
    (ok : perform p s (.Call dst (.Fn k) xs gs) = .ok d) :
    let ev := act machine b c (invoke p d.advice k false)
    ev.status = .running → Saved p sites f b ev.state d.data c.saved →
      InvAt p sites f b ev.state d.data := by
  cases body : g.body with
  | none =>
    have keep := Facts.immediateCall valid target body ok
    simp only [invoke,target,body]
    split
    · intro running; contradiction
    · split
      · intro running; contradiction
      · exact fun _ held => ⟨⟨_,none,keep,trivial,routes,ready⟩,held⟩
  | some code =>
    obtain ⟨ran,advice⟩ := ordinaryCall target body ok
    simp only [invoke,advice,target,body,Bool.false_eq_true,if_false]
    exact invokeNext all target body valid ready prior ran

theorem returned (ok : (act machine b c .ret).status = .running)
    (saved : Saved p sites f b (act machine b c .ret).state s c.saved)
    (height : (act machine b c .ret).state.saved.length = s.saved.length) :
    InvAt p sites f b (act machine b c .ret).state s := by
  simp only [act] at ok saved height ⊢
  split at *
  · contradiction
  · rename_i frame tail eq
    rw [eq] at saved height
    obtain ⟨now,other⟩ := savedCons.mp saved
    exact ⟨now 0 _ _ (.here _ _) height.symm (by intros; omega),other⟩

#print axioms invokeNext
#print axioms direct
#print axioms returned
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
