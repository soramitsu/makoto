import HostFlowAdvance
import HostFlowDrive
import HostFlowEntry
import DataBytes

/-! A checked function entered in its original program. The bound on
    control fuel is needed only to identify a step-budget stop. This
    result allows named language faults and says nothing about the
    termination of a divergent function or an external request. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {obs : Machine.Obs}
  {fid : Nat} {c : Raw.Config Window} {m : Calls.State} {bs : List UInt8}

theorem advances (good : function p f = true) : Advances p f b obs :=
  fun inv room w rs => advance good inv room w rs

def Safe (p : Schema.Program) (f : Func) (b : Raw.Budget) (n : Nat)
    (c : Raw.Config Window) (start : Machine.Memory obs) : Prop :=
  (∀ k z t, Full.Live machine (Machine.engine obs) p f b k c start z t →
    Inv p f z t.calls ∧ k + Raw.rank b z ≤ Raw.rank b c) ∧
  ((∃ out, Full.drive machine (Machine.engine obs) p f b n c start = .success out ∧
      Full.Correct machine (Machine.engine obs) p f b c start out) ∨
    ∃ why i ticks, Full.drive machine (Machine.engine obs) p f b n c start = .rejected why i ticks ∧
      why ∈ [Full.Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] ∧
      Reason p f b n c start why i ticks ∧
      (why = .limit → Raw.rank b c < n →
        ∃ k z t, Full.Live machine (Machine.engine obs) p f b k c start z t ∧
          k < n ∧ Full.spent machine b z = true ∧
          i = Full.place machine z.live.stack ∧ ticks = z.ticks + 1))

theorem safe (good : function p f = true) (inv : Inv p f c m)
    (distinct : (Calls.engine.books m).Nodup)
    (w : Effects.World) (rs : Machine.Tape obs) (n : Nat) :
    Safe p f b n c ⟨m,w,rs⟩ := by
  have step : Advances p f b obs := advances good
  refine ⟨fun _ _ _ path => remains step inv path,?_⟩
  rcases outcome step inv w rs n with ⟨out,run,correct⟩ | ⟨why,i,ticks,bad,cause,where'⟩
  · exact .inl ⟨out,run,correct distinct⟩
  · refine .inr ⟨why,i,ticks,bad,cause,where',?_⟩
    rintro rfl enough
    obtain ⟨k,z,t,path,_,less,spent,atSite,time⟩ := rankBound step inv w rs enough bad
    exact ⟨k,z,t,path,less,spent,atSite,time⟩

def Protected (p : Schema.Program) (fid : Nat) (f : Func) : Prop :=
  ∀ args, Static.Admissible p f args → ∀ b : Raw.Budget, 0 < b.depth →
    ∀ input : Calls.Oracle, ∃ s code, f.body = some code ∧ Calls.prepare p f args = some s ∧
      ∀ (obs : Machine.Obs) (w : Effects.World) (rs : Machine.Tape obs) (n : Nat),
        Safe p f b n ⟨Raw.start machine fid code,[],0⟩ ⟨Calls.boot f fid s b input,w,rs⟩

theorem protectedEntry (good : function p f = true) (index : p.fns[fid]? = some f) :
    Protected p fid f := by
  intro args admissible b depth input
  obtain ⟨s,code,body,prep,inv,distinct⟩ := entry good index admissible depth input
  exact ⟨s,code,body,prep,fun _ w rs n => safe good inv distinct w rs n⟩

theorem fromBytes (read : decodeAll bs = some p)
    (ok : p.fns[fid]?.any (function p) = true) :
    (∀ q, Represents bs q ↔ q = p) ∧
      ∃ f, p.fns[fid]? = some f ∧ f.body.isSome = true ∧ Protected p fid f := by
  obtain ⟨f,index,good⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨code,body,_⟩ := (functionParts good).2.2.2
  exact ⟨uniqueAt read,f,index,by rw [body]; rfl,protectedEntry good index⟩

#print axioms advances
#print axioms safe
#print axioms protectedEntry
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow
