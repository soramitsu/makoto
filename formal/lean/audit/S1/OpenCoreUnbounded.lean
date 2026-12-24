import OpenCoreTable

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open Bridge.Emit
open Calls (Rank)
open Calls.Mixed (dispatch)

namespace General
variable {p : Schema.Program} {r : Rank} {n : Nat} {gs : List Goal}

/-- Recover the history of every procedure call. The checked dispatch
bound is allowed to depend on the program, the arguments and the input
stack. Uniqueness holds among all checked and unchecked derivations. -/
theorem covered (all : Complete p r n) (m d : Nat) : FullTrace.Covered p (dispatch p m d) := by
  induction d with
  | zero => intro i args t x ran; contradiction
  | succ d ih =>
    intro i args t x ran
    have ok := ran
    rw [dispatch] at ok
    obtain ⟨g,pos,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨test,ok⟩ := guard_ok ok
    obtain ⟨idx,other,adm⟩ := Calls.Mixed.eligible_iff.mp test
    obtain ⟨u,exec,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨y,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,_,depth,run,answer⟩ :=
      reaches all (r i+1) (Nat.lt_succ_self _) idx other pos read args adm
    cases Calls.Mixed.deterministic (show Calls.Mixed.Runs p i args (t,x) from ⟨m,d+1,.inl ran⟩)
      ⟨n,depth,.inl run⟩
    exact ⟨g,b,pos,read,adm,answer,FullTrace.fromBlock ih exec⟩

theorem procedures (all : Complete p r n) : Procedures p := by
  intro i f idx other pos
  obtain ⟨_,done,_⟩ := numeric all idx other pos
  obtain ⟨b,read⟩ := Calls.Mixed.procedure_body done
  refine ⟨b,read,?_⟩
  intro args adm
  obtain ⟨t,x,d,run,ans⟩ := reaches all (r i+1) (Nat.lt_succ_self _) idx other pos read args adm
  obtain ⟨_,_,pos',read',_,_,es,trace,good⟩ := covered all n d run
  cases Option.some.inj (pos'.symm.trans pos)
  cases Option.some.inj (read'.symm.trans read)
  exact ⟨t,x,es,ans,good,fun u ys =>
    ⟨fun h => FullTrace.unique h trace,fun ⟨e,q⟩ => e ▸ q ▸ trace⟩⟩

theorem sound (done : regenerate p r n = some gs) (valid : Valid gs) : Coverage p := by
  obtain ⟨_,all,i,f,start,_,pos⟩ := complete done valid
  obtain ⟨goals,atI,proved⟩ := all i f pos
  rw [item,if_pos (beq_iff_eq.mpr start),main] at atI
  obtain ⟨_,atI⟩ := guard_ok atI
  obtain ⟨raw,read,atI⟩ := Option.bind_eq_some_iff.mp atI
  obtain ⟨last,ending,atI⟩ := Option.bind_eq_some_iff.mp atI
  obtain ⟨ret,atI⟩ := guard_ok atI
  obtain ⟨q,generated,atI⟩ := Option.bind_eq_some_iff.mp atI
  cases atI
  have final : MixedEntry.UnitReturn raw := by
    obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp ending
    refine ⟨last,by rw [eq,List.dropLast_concat],?_⟩
    unfold Structured.finish at ret
    split at ret
    · assumption
    · contradiction
  have ready : Calls.Mixed.Ready p r i n f (initial []) := by
    intro j g b vs _ idx other atFn seen ok
    exact reaches all (_ + 1) (Nat.lt_succ_self _) idx other atFn seen vs ok
  have sc : Scoped ({} : Cursor).path := ⟨by simp,by simp⟩
  have real : Realizes ({} : Cursor).path (initial []) (fun _ => 0) :=
    ⟨trivial,by simp [Holds],by simp⟩
  have frame : Frame f (initial []) := by simp [Frame,initial]
  have compiled := Calls.Mixed.block_sound ready n generated
  obtain ⟨t,σ,d,run,fit,_,_,_⟩ := compiled.safe sc proved frame real (fun _ _ => rfl)
  obtain ⟨es,trace,good⟩ := FullTrace.fromBlock (covered all n d)
    (run d n (Nat.le_refl _) (Nat.le_refl _))
  exact ⟨procedures all,i,f,raw,t,es,start,pos,read,final,fit,good,fun u ys =>
    ⟨fun h => FullTrace.unique h trace,fun ⟨e,q⟩ => e ▸ q ▸ trace⟩⟩

#print axioms covered
#print axioms procedures
#print axioms sound
end General
end Makoto.S1.CoreVC.Native.OpenCore
