import HostTypedDetachOwnership
import HostCellDecisionBytes

/-! The same decoded decision certificate and heap oracle determine
    both the registered Tasks state and the full cooperative trace.
    Under the original budget the parent cannot detach. The continuation
    uses only the explicitly increased budget from the same live cut. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

open HostLive.StaticFlow.Worker.Joint.Single (cells)
variable {s : Mutex.Chain} {o : Heap.Oracle} {header launch z child : Start}
    {stop final : Post.Config} {yes : Bool} {bs : List UInt8}

def Paired (p : Schema.Program) (o : Heap.Oracle) (s : Mutex.Chain) (launch z child : Start)
    (yes : Bool) (stop final : Post.Config) : Prop :=
  let r := incoming s o launch
  let t := resultPool r z child yes
  Post.FromSpawn p o s t z (Post.selected yes) stop final ∧
  t.tasks.read 2 = (if yes then some (.live 14 child) else none) ∧
  t.cells.next = 3 ∧ Cells.project t = Cells.project r ∧ Lockable (Cells.project t) ∧
  Owned p z yes stop final ∧
  (∀ seed now log codes v, Run p launch z child stop final yes
    (registry s o launch seed now log) codes v) ∧
  (yes = true → ∃ l body,
    final.live.stack = [.loop l .top false,.block ⟨body,22⟩] ∧ l.site = 32) ∧
  (yes = false → ∃ w rest x next, final.live.stack = .block w :: rest ∧
    Raw.machine.fetch w = some (x,next) ∧
    x = ⟨.Call (some 40) (.Fn 28) [.Value (.Copy 27)] [],61,x.span⟩)

theorem paired (h : Scheduled p o s header launch z child)
    (ok : Post.validate p z (Post.selected yes) = some (stop,final)) :
    Paired p o s launch z child yes stop final := by
  obtain ⟨path,worker⟩ := Post.fromSpawn h yes ok
  obtain ⟨next,exactCells,rights⟩ := registered h yes
  refine ⟨path,worker,next,exactCells,rights,owned h ok,fun _ _ _ => replay h ok _,?_,?_⟩
  · rintro rfl; exact Post.Path.detached (i := 2) path.path
  · rintro rfl; exact Post.Path.close path.path

theorem fromBytes (ok : Decision.inspect bs = some (p,s)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    ∃ header launch z child, launch.ctrl.ticks = 57 ∧ z.ctrl.ticks = 62 ∧
      Captures child ∧ Raw.beginAt Raw.machine p 14 = some child.ctrl ∧
      ∀ o : Heap.Oracle, o 0 = true → o 1 = true →
      Scheduled p o s header launch z child ∧ prepare p o launch = some (z,request54) ∧
      ∀ yes, ∃ stop final, Post.validate p z (Post.selected yes) = some (stop,final) ∧
        Paired p o s launch z child yes stop final := by
  letI : Raw.Full.Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨unique,launch,z,child,_,_,_,checked,_⟩ := Decision.inspectSound ok
  obtain ⟨header,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  have start := scheduled input fn (o := fun _ => true) rfl rfl
  refine ⟨unique,header,launch,z,child,start.approach.atCopy.ticks,start.control,
    captured start,(checkedChild start).1,?_⟩
  intro o one two
  have h := scheduled input fn one two
  have trace : checkPath p launch = some z := by
    simp only [Mutex.Accept.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at input
    obtain ⟨_,_,_,_,_,_,_,_,_,route,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := input
    exact route
  refine ⟨h,h.approach.prepared fn trace,?_⟩
  intro yes
  cases yes with
  | false =>
    obtain ⟨_,ready⟩ := checked.refused
    exact ⟨_,_,ready,paired h ready⟩
  | true =>
    obtain ⟨_,ready⟩ := checked.granted
    exact ⟨_,_,ready,paired h ready⟩

#print axioms paired
#print axioms fromBytes
end Makoto.S1.Cooperative.Network.Typed.Detach
