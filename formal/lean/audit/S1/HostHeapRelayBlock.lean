import HostHeapRelayCall

/-! Induction on the checker's structural bound. Both recursive uses
    are on decoded blocks. The child resumes the caller at the original
    cursor only after exporting its unique remaining local handle. -/
namespace Makoto.S1.HostReserve.Shared.Relay
open Schema Raw Full Raw.Full.SharedHeap Alias
open Handoff (parked)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {last : Scope} {cell : Cell} {x : Window} {k : Spine Window} {code tail : Block}
    {fid tick ticks frames n bound fuel cost depth : Nat} {ids saved slots out : List Nat}
    {chain : List Link} {callers : List (Raw.Frame Window)}

theorem block (pos : machine.rest x = code ++ tail)
    (fit : fits p false 64 a.ty cell.value = true)
    (ok : scan p a fuel (current f chain) slots code = some (out,cost,depth))
    (safe : Good (held f chain cell n ids saved slots).mem)
    (deep : callers.length + depth + 1 ≤ bound) (room : tick + cost ≤ ticks)
    (after : ∀ z, machine.rest z = tail → Good (held f chain cell n ids saved out).mem →
      Run bound p f a o (pc fid z k callers (tick+cost))
        (held f chain cell n ids saved out) last ticks frames) :
    Run bound p f a o (pc fid x k callers tick)
      (held f chain cell n ids saved slots) last ticks (frames+cost) := by
  induction fuel generalizing chain callers code tail x k fid slots saved out tick cost depth frames with
  | zero => contradiction
  | succ fuel ih =>
    cases code with
    | nil =>
      simp only [scan,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl,rfl⟩ := ok
      exact after x pos safe
    | cons stmt rest =>
      obtain ⟨op,site,sp⟩ := stmt
      rw [List.cons_append] at pos
      obtain ⟨y,found,next⟩ := StaticBox.Series.head pos
      rw [scan] at ok
      cases pick : route p op with
      | none =>
        simp only [pick,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨more,localStep,_,c,_,again,rfl,rfl,rfl⟩ := ok
        obtain ⟨_,plain,_,noBranch,noReturn,_⟩ :=
          Alias.progress (n := n) (ids := ids) localStep fit o site sp
        obtain ⟨eff,empty⟩ := effectAtSlot (ids := ids) (n := n) (saved := saved) localStep fit o
        have kept := effectKept safe eff
        have reply := carried eff pick noBranch noReturn
        rw [show tick+(c+1) = tick+1+c by omega] at after
        have done := ih (tick := tick+1) next again kept.1 deep (by omega) after
        rw [← Nat.add_assoc frames c 1]
        exact ordinary pos found reply noBranch kept Alias.view.2.2.2.2 empty plain (by omega) done
      | some request =>
        obtain ⟨d,i,j⟩ := request
        have call := routed pick
        subst op
        simp only [pick,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
          Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨u,fn,xs,c,h,body,_,rfl,_,m,r,later,rfl,rfl,rfl⟩ := ok
        have yes := checked fn
        obtain ⟨_,kept,resumed,_⟩ := pushed yes.slot yes.space yes.on yes.off yes.small safe
        rw [show tick+(c+2+m) = tick+1+c+1+m by omega] at after
        have finish := ih (tick := tick+1+c+1) next later resumed (by omega) (by omega) after
        let start := machine.start (u.code ++ [u.ret])
        have init : machine.rest start = u.code ++ [u.ret] := machine.init _
        have go : Run bound p f a o
            (pc i start [] ((pc fid y k callers tick).live::callers) (tick+1))
            (held f (⟨u.fn,d⟩::chain) cell n ids (pending chain saved slots j) [0])
            last ticks (frames+m+1+c) := by
          refine ih (chain := ⟨u.fn,d⟩::chain) (depth := h) init body kept.1 ?_ ?_ ?_
          · simp; omega
          · omega
          intro z final _
          exact returning final yes resumed (by omega) finish
        rw [show frames + (c+2+m) = frames+m+1+c+1 by omega]
        exact entering pos found pick yes safe (by omega) (by omega) go

#print axioms block
end Makoto.S1.HostReserve.Shared.Relay
