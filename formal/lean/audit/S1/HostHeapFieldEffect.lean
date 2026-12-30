import HostHeapFieldIndex

/-! The selected local operation always completes and preserves the active
    frame, the size of borrowed slices, and the labels of every vector. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def accepted (p : Schema.Program) (f : Func) (st : Static.St) : StmtKind → Bool
  | .BoundsCheck _ (.Const c) q => fixed p f st c q
  | k => dataOp k

def localCheck (p : Schema.Program) (f : Func) (st : Static.St) (op : StmtKind) := do
  guard (Calls.gentle f op && accepted p f st op)
  Static.atomic p f st op

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
    {st u : Static.St} {op : StmtKind} {site : Nat} {loc : Span} {r : Store}

theorem succeeds (names : Valid r) (model : Static.Models p f st r)
    (eq : Static.atomic p f st op = some u) (yes : accepted p f st op = true) :
    ∃ d, Full.perform f r op = .ok d ∧ Valid d.data := by
  unfold accepted at yes
  split at yes
  · exact indexOk names model eq yes
  cases hit : Full.perform f r op with
  | ok d => exact ⟨d,rfl,keeps names yes hit⟩
  | error e =>
    have safe := Static.atomicOk model eq
    rw [hit] at safe
    exact False.elim ((show Static.Named e from safe).1 (quiet yes hit))

theorem flat {l : Nat} {d : LocalDecl} (ok : Static.atomic p f st op = some u)
    (yes : accepted p f st op = true) (inside : l ∈ Calls.whole op)
    (decl : f.locals[l]? = some d) : Static.sliced p d.ty = false := by
  cases op <;> simp only [Calls.whole,List.not_mem_nil] at inside <;> try contradiction
  all_goals simp only [Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Prod.exists] at ok
  case Let =>
    obtain ⟨_,_,_,_,bound⟩ := ok
    simp only [List.mem_singleton] at inside
    subst inside
    exact Calls.boundFlat bound decl
  case Assign =>
    obtain ⟨_,_,_,_,_,_,_,ok⟩ := ok
    split at inside <;> try contradiction
    rename_i root
    simp only [root,if_true] at ok
    simp only [List.mem_singleton] at inside
    subst inside
    exact Calls.boundFlat ok decl
  case BoundsCheck =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := ok
    simp only [List.mem_singleton] at inside
    subst inside
    exact Calls.boundFlat bound decl

theorem effect (names : Named s)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (ok : localCheck p f st op = some u) (o : Oracle) :
    ∃ out, HostReserve.perform o p s op = .ok {data := put s 0 s.stock out} ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls out) ∧
      Valid out ∧ Raw.plan p {} ⟨op,site,loc⟩ = .next := by
  simp only [localCheck,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,⟨gentle,yes⟩,check⟩ := ok
  obtain ⟨d,hit,valid⟩ := succeeds names live.model check yes
  have safe := Static.atomicOk live.model check
  rw [hit] at safe
  obtain ⟨before,after,model⟩ := (show Static.After p f u d from safe)
  have step := Calls.insideOk hit
  refine ⟨d.data,?_,?_,live.put closed model (live.tickets.atomic check hit),valid,?_⟩
  · have free : ((Calls.touched op).all fun l => !s.host.calls.live.views.contains l) = true := by
      rw [live.shared]
      exact (Bool.and_eq_true_iff.mp gentle).1
    have ordinary : HostReserve.perform o p s op =
        HostBox.ordinary s (Machine.ordinary s.host
          (do let out ← Calls.inside f s.host.calls.live.store op
              return ⟨Machine.put s.host.calls out.data,out.advice,out.result⟩)) := by
      have normal : HostReserve.perform o p s op =
          HostBox.ordinary s (Machine.ordinary s.host (Calls.perform p s.host.calls op)) := by
        cases op <;> first | rfl | contradiction
      rw [normal,Calls.perform,live.active,free]
      cases op <;> first | rfl | contradiction
    rw [ordinary,step]
    simp only [bind,Except.bind,before,after]
    rfl
  · exact fun l d decl slice => Calls.insideStays
      (fun here => by rw [flat check yes here decl] at slice; contradiction) step
  cases op <;> first | rfl | contradiction

#print axioms effect
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
