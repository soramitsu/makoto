import HostStaticSequence
import DataCallStep

/-! The selected driver's successful local instructions and host writes
    preserve the slice lengths required by an eventual caller restore. -/
namespace Makoto.S1.HostLive.StaticSite
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f : Func} {views : List Nat} {st u : Static.St}
  {m : Calls.State} {k : StmtKind} {obs : Machine.Obs} {w : Effects.World}
  {rs : Machine.Tape obs} {d : Machine.Change obs}
  {s out : Store} {a : Site} {t : Host.State}

/-- The destination is signed status, never a slice. The only array
    that can change keeps the number of bytes in the original root. -/
theorem writtenFixed (dest : resultSlot f a.dst = true)
    (wrote : Written s a.dst a.slot a.old t out) : Calls.Fixed p f s out := by
  intro i decl atLocal slice v loc
  by_cases hit : i = a.dst
  · subst i
    simp only [resultSlot,atLocal,Bool.and_eq_true,decide_eq_true_eq] at dest
    rw [dest.1.1.2] at slice
    contradiction
  by_cases buf : a.slot = some i
  · rw [wrote.buffer i buf] at loc
    cases loc
    refine .inr ⟨_,(wrote.prior i buf).1,rfl,?_⟩
    simp [HostLive.encode,Full.Value.children,wrote.bufferLength]
  · exact .inr ⟨v,by rw [← wrote.other i hit buf]; exact loc,rfl,rfl⟩

private theorem localAtomic (ok : Static.atomic p f st k = some u) :
    Calls.atomic Calls.values p f st k = some u := by
  cases k
  case Call => contradiction
  case Assign q o =>
    simp only [Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
    obtain ⟨decl,found,_,⟨mutableSlot,late⟩,rest⟩ := ok
    have writable : Calls.writable f q.localId = true := by
      simp [Calls.writable,List.getElem?_eq_none late,found,mutableSlot]
    simp only [Calls.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded]
    exact ⟨(),writable,rest⟩
  all_goals exact ok

private theorem ordinaryFixed (ok : Calls.atomic Calls.values p f st k = some u)
    (nocall : ∀ dst i args ghosts, k ≠ .Call dst (.Fn i) args ghosts)
    (live : Frame p f views st m)
    (quiet : ((Calls.touched k).all fun l => !views.contains l) = true)
    (ran : Machine.perform p ⟨m,w,rs⟩ k = .ok d) :
    Calls.Fixed p f m.live.store d.data.calls.live.store := by
  have checked : Calls.action Calls.values p f k st = some ⟨some u,[]⟩ := by
    cases k
    case Call dst callee args ghosts => cases callee; exact absurd rfl (nocall _ _ _ _)
    all_goals first | contradiction | exact Option.map_eq_some_iff.mpr ⟨_,ok,rfl⟩
  have protectedViews : ((Calls.touched k).all fun l => !m.live.views.contains l) = true := by
    rw [live.shared]
    exact quiet
  have plain : Machine.marked p k = false := by
    cases k
    case Call dst callee args ghosts => cases callee; exact absurd rfl (nocall _ _ _ _)
    all_goals rfl
  have dispatch : Machine.perform p ⟨m,w,rs⟩ k =
      Machine.ordinary ⟨m,w,rs⟩ (do
        let e ← Calls.inside f m.live.store k
        return ⟨Machine.put m e.data,e.advice,e.result⟩) := by
    simp only [Machine.perform,plain,Bool.false_eq_true,ite_false,Calls.perform,
      live.active,protectedViews]
    cases k
    case Call dst callee args ghosts => cases callee; exact absurd rfl (nocall _ _ _ _)
    all_goals first | rfl | contradiction
  rw [dispatch] at ran
  cases done : Calls.inside f m.live.store k with
  | error why => rw [done] at ran; contradiction
  | ok change =>
    rw [done] at ran
    cases ran
    exact Calls.insideFixed checked done

/-- Includes writes through exclusive parameters, checked with the
    ordinary call checker's broader assignment rule. -/
theorem assignFixed {q : Schema.Place} {o : Schema.Operand}
    (ok : Calls.atomic Calls.values p f st (.Assign q o) = some u)
    (live : Frame p f (Calls.viewsOf f) st m)
    (quiet : Calls.gentle f (.Assign q o) = true)
    (ran : Machine.perform p ⟨m,w,rs⟩ (.Assign q o) = .ok d) :
    Calls.Fixed p f m.live.store d.data.calls.live.store :=
  ordinaryFixed ok (by simp) live (Bool.and_eq_true_iff.mp quiet).1 ran

theorem instructionFixed (checked : instruction p f views st k = some u)
    (live : Frame p f views st m)
    (ran : Machine.perform p ⟨m,w,rs⟩ k = .ok d) :
    Calls.Fixed p f m.live.store d.data.calls.live.store := by
  unfold instruction at checked
  split at checked
  · obtain ⟨a,ok,_⟩ := site checked live
    obtain ⟨_,_,done⟩ := Machine.admitted ok rs w
    rw [Machine.host ok done] at ran
    cases ran
    have prep := (Machine.checked ok).2.1
    exact writtenFixed (prepared prep).destination (HostLive.safe prep done).store
  · split at checked <;> try contradiction
    rename_i quiet
    exact ordinaryFixed (localAtomic checked) (by
      rintro dst i args ghosts rfl
      contradiction) live quiet ran

#print axioms writtenFixed
#print axioms assignFixed
#print axioms instructionFixed
end Makoto.S1.HostLive.StaticSite
