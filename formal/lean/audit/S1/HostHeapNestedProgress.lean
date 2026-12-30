import HostHeapNestedFinish

/-! Prove the horizon result with enough scratch names for every
    checked segment. Restrict that proof to the exact request. No
    bound on the number of actual loop iterations is assumed. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {req : HostBox.Request obs}
    {direct patience depth n : Nat} {a : Bound} {u : Static.St} {c : Config Window}
    {s : Memory obs} {store : Store}

def reserve (req : HostBox.Request obs) (a : Bound) : HostBox.Request obs :=
  {req with fuel := req.fuel + (a.work req.fuel + 1)
            budget := {req.budget with steps := req.budget.steps + (a.work req.fuel + 1)}}

theorem stock (req : HostBox.Request obs) (a : Bound) (f : Func) (store : Store) :
    ∃ tail, HostBox.start (reserve req a) f store =
      VC.Bound.grow (HostBox.start req f store) tail := by
  let base := (HostBox.visible (Calls.boot f req.fid store req.budget req.input)).foldr Nat.max 0 + 1
  refine ⟨List.range' (base + req.fuel) (a.work req.fuel+1),?_⟩
  simp only [HostBox.start,HostBox.initial,reserve,VC.Bound.grow,List.range'_append_1,base,Calls.boot]

theorem progress (index : p.fns[req.fid]? = some f)
    (ok : check p f direct patience depth = some a)
    (cap : 1 + a.depth ≤ req.budget.depth)
    (init : Raw.beginAt machine p req.fid = some c)
    (prep : Calls.prepare p f req.args = some store) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs req.oracle)
      p f req.budget req.fuel c (HostBox.start req f store)) := by
  obtain ⟨decl,xs,arg,site,loc,u,body,scanOk,exit⟩ := checked ok
  let large := reserve req a
  let j := job p f large
  let data := HostBox.start large f store
  let code := xs ++ [⟨.Return arg,site,loc⟩]
  have initial : Raw.beginAt machine p req.fid = some (j.cfg 0 [.block (machine.start code)]) := by
    simp only [Raw.beginAt,index,body,Option.bind_eq_bind,Option.bind_some];rfl
  cases Option.some.inj (init.symm.trans initial)
  obtain ⟨active,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep large.budget req.input
  have positive : 0 < large.budget.depth := by change 0 < req.budget.depth;omega
  have sync : Calls.Synced large.budget (j.cfg 0 [.block (machine.start code)]) data.host.calls :=
    Calls.bootSynced positive initial
  have ready : Ready j (Static.begin f) data := ⟨decl,active,frame,long,sync⟩
  have stockLength : data.stock.length = large.fuel := List.length_range'
  have run := returned (req := large) (s := data) (n := req.fuel) (site := site) (loc := loc)
    (scanned j direct patience depth scanOk) ready exit (Nat.le_add_left _ _) cap
    (by rw [stockLength];exact Nat.le_add_left _ _)
  obtain ⟨tail,names⟩ := stock req a f store
  have time : req.budget.steps ≤ large.budget.steps := Nat.le_add_right _ _
  have size : req.fuel ≤ (HostBox.start req f store).stock.length :=
    Nat.le_of_eq List.length_range'.symm
  apply Lap.restrict (extra := tail) time rfl size (Nat.le_refl _)
  rw [← names]
  exact run

theorem generated {input : VC.Input} (index : p.fns[input.fid]? = some f)
    (ok : check p f direct patience depth = some a) (args : Static.Admissible p f input.args)
    (cap : 1 + a.depth ≤ input.budget.depth) :
    VC.conditions p input obs true post := by
  obtain ⟨decl,xs,arg,site,loc,u,body,_⟩ := checked ok
  let code := xs ++ [⟨.Return arg,site,loc⟩]
  let c : Config Window := ⟨Raw.start machine input.fid code,[],0⟩
  have init : Raw.beginAt machine p input.fid = some c := by
    simp only [Raw.beginAt,index,body,Option.bind_eq_bind,Option.bind_some];rfl
  have prep := StaticFlow.initialized decl args
  refine ⟨by omega,f,c,_,index,init,prep,VC.every.mpr ?_⟩
  intro oracle tape
  exact progress (req := VC.actual input oracle tape) index ok cap init prep

#print axioms stock
#print axioms progress
#print axioms generated
end Makoto.S1.HostReserve.StaticBox.Lap.Nested
