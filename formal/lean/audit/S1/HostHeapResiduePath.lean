import HostHeapResidueIndex

/-! The producer and the actual BoundsCheck each take one Core tick.
    The intermediate state is valid even if the supplied execution
    budget ends between the instructions. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def kind : StmtKind → Prop
  | .Let .. | .BoundsCheck .. => True
  | _ => False

variable {obs : Obs} {j : Job obs} {s : Memory obs} {op : StmtKind}
    {p : Schema.Program} {f : Func} {st u : Static.St} {r : Store}
    {x y : Window} {site tick : Nat} {loc : Span} {k : Spine Window}

private theorem flat {l : Nat} {d : LocalDecl}
    (yes : kind op) (ok : Static.atomic p f st op = some u)
    (inside : l ∈ Calls.whole op) (decl : f.locals[l]? = some d) :
    Static.sliced p d.ty = false := by
  cases op <;> try contradiction
  all_goals
    simp only [Calls.whole,List.mem_singleton] at inside
    subst l
    simp only [Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Static.guarded,Prod.exists] at ok
  case Let =>
    obtain ⟨_,_,_,_,bound⟩ := ok
    exact Calls.boundFlat bound decl
  case BoundsCheck =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := ok
    exact Calls.boundFlat bound decl

theorem advanceSlot (ready : Ready j st s)
    (yes : kind op) (gentle : Calls.gentle j.f op = true)
    (check : Static.atomic j.p j.f st op = some u)
    (hit : Full.perform j.f s.host.calls.live.store op = .ok {data := r})
    (found : machine.fetch x = some (⟨op,site,loc⟩,y)) (time : tick < j.b.steps) :
    let t := put s 0 s.stock r
    Ready j u t ∧ j.path 1 tick (.block x::k) s (tick+1) (.block y::k) t := by
  have live := ready.frame
  have safe := Static.atomicOk live.model check
  rw [hit] at safe
  have post : Static.After j.p j.f u {data := r} := safe
  have frame := live.put (Calls.declaredParts ready.declared).2.1 post.2.2
    (live.tickets.atomic check hit)
  have inside := Calls.insideOk hit
  have fixed : Calls.Fixed j.p j.f s.host.calls.live.store r := by
    intro l d decl slice
    exact Calls.insideStays
      (fun mem => by rw [flat yes check mem decl] at slice; contradiction) inside
  have next : Ready j u (put s 0 s.stock r) :=
    ⟨ready.declared,⟨ready.active.fn,ready.active.views,ready.active.back⟩,frame,
      ready.sized.fixed fixed,ready.aligned⟩
  refine ⟨next,?_⟩
  apply advance (mark := .next) (a := {}) next
  · rw [effectAt,found]
    have free : ((Calls.touched op).all fun l => !s.host.calls.live.views.contains l) = true := by
      rw [live.shared]
      exact (Bool.and_eq_true_iff.mp gentle).1
    have ordinary : HostReserve.perform j.oracle j.p s op =
        HostBox.ordinary s (Machine.ordinary s.host
          (do let out ← Calls.inside j.f s.host.calls.live.store op
              return ⟨Machine.put s.host.calls out.data,out.advice,out.result⟩)) := by
      have normal : HostReserve.perform j.oracle j.p s op =
          HostBox.ordinary s (Machine.ordinary s.host (Calls.perform j.p s.host.calls op)) := by
        cases op <;> first | rfl | contradiction
      rw [normal,Calls.perform,live.active,free]
      cases op <;> first | rfl | contradiction
    change HostReserve.perform j.oracle j.p s op = _
    rw [ordinary,inside]
    rfl
  have plan : Raw.plan j.p {} ⟨op,site,loc⟩ = .next := by
    cases op <;> first | rfl | contradiction
  rw [Static.fetched' (k := k) rfl found time rfl,plan]
  rfl

#print axioms advanceSlot
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Residue
