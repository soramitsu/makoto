import HostProjectedCallsEnter

/-! Return every exclusive loan at its recorded target before storing
    the value. The restored activation keeps its own outer loans and
    resumes at the checked caller window with the updated stock. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}

theorem finish {arg : Option Schema.Operand}
    (h : Active p ids root a f L st fid saved m)
    (found : machine.fetch x = some (⟨.Return arg,site,loc⟩,y))
    (leave : Across.exit p f st (.Return arg) = true)
    (room : tick < a.budget.steps) (k : Spine Window) :
    Step p ids root a (pc fid saved tick (.block x::k)) m := by
  simp only [Across.exit,Bool.and_eq_true,Option.isSome_iff_exists] at leave
  obtain ⟨quiet,_,act⟩ := leave
  have held := h.held
  generalize eq : m.host.calls.saved = prior at held
  cases held with
  | home =>
    obtain ⟨out,val,ret,shape,final,_⟩ := StaticFlow.declaredReturn (m := m.host.calls)
      (root := ⟨f,a.args⟩) rfl h.sized h.decl h.active h.standing eq quiet act
        m.host.world m.host.tape
    refine .done (z := Across.put m 0 m.stock out) (v := val) ?_ shape ?_ final ?_
    · simp only [pc,frame,effectAt,found]
      change HostBox.ordinary _ (Machine.perform p
        ⟨m.host.calls,m.host.world,m.host.tape⟩ (.Return arg)) = _
      rw [ret]
      rfl
    · rw [Static.fetched' (k := k) rfl found room rfl]
      rfl
    have fn : p.fns[m.host.calls.live.fid]? = some f := h.standing.fn
    simp only [Calls.finish,Machine.put,fn,Bool.and_eq_true] at final
    exact Static.fitsHas final.2.1
  | @caller owner _ _ up _ _ u size tail old rest decl parent sized tickets names wait resume older =>
    obtain ⟨out,ret,fixed,frameOk⟩ := StaticFlow.stackReturn (m := m.host.calls)
      h.decl h.active h.standing eq h.sized quiet act tickets wait parent
        (Calls.declaredParts decl).2.1 m.host.world m.host.tape
    have valid := Borrow.finishCall eq names h.names ret
    let result : HostBox.Memory obs :=
      {m with host := {m.host with calls :=
        ⟨{up with store := out},m.host.calls.input,rest,m.host.calls.room+1⟩}}
    have active : Active p ids root a owner size u up.fid old result := by
      refine ⟨decl,⟨parent.fn,parent.views,parent.back⟩,rfl,frameOk,sized.fixed fixed,valid,?_,older⟩
      have height := h.height
      change m.host.calls.room+1+old.length+1 = a.budget.depth
      rw [List.length_cons] at height
      omega
    apply moves (advice := {}) (mark := .ret) (tick := tick+1) active resume
    · simp only [pc,frame,effectAt,found]
      change HostBox.ordinary _ (Machine.perform p
        ⟨m.host.calls,m.host.world,m.host.tape⟩ (.Return arg)) = _
      rw [ret]
      rfl
    rw [Static.fetched' (k := k) rfl found room rfl]
    rfl

#print axioms finish
end Makoto.S1.HostReserve.Projected.CallsFlow
