import HostHeapStorageScan

/-! Check the decoded function once, carry every well-named input
    through the actual driver and transfer to the requested time limit. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def inspect (p : Schema.Program) (f : Func) (patience depth : Nat) : Option Unit := do
  guard (Calls.declared p f)
  let code ← f.body
  let out ← scan p f patience depth (Static.begin f) code
  guard (out.next.isNone && out.exits.isEmpty)

variable {obs : Obs} {p : Schema.Program} {f : Func} {req : HostBox.Request obs}
    {n tick d patience depth : Nat} {st : Static.St} {c : Config Window} {s : Memory obs}
    {store : Store} {j : Job obs} {xs : Block}

theorem member (pass : inspect p f patience depth = some ()) :
    Calls.declared p f = true ∧
    ∃ code, f.body = some code ∧ scan p f patience depth (Static.begin f) code = some ⟨none,[]⟩ := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at pass
  obtain ⟨_,decl,code,found,⟨_,_⟩,ran,noneNext,noExits⟩ := pass
  cases noneNext
  cases noExits
  exact ⟨decl,code,found,ran⟩

theorem completed (run : Runs n j st xs ⟨none,[]⟩) (le : d ≤ n) (names : Named s)
    (ready : Ready j st s)
    (cap : j.saved.length + 1 + d ≤ j.b.depth) (room : Room j tick s d) :
    Reentrant.Reach j d tick [.block (machine.start xs)] s (Early.ReturnAt j) := by
  have start : machine.rest (machine.start xs) = xs ++ [] := by
    rw [List.append_nil];exact machine.init _
  refine Reentrant.Reach.bind (run (k := []) le names ready start cap room) ?_
  intro i z h r _ space post
  rcases post with ret|⟨_,normal⟩
  · exact Reentrant.Reach.here space ret
  rcases normal with ⟨_,_,_,impossible,_⟩|⟨_,_,_,_,impossible,_⟩ <;> contradiction

theorem returned {xs : Block}
    (route : Runs n (job p f req) (Static.begin f) xs ⟨none,[]⟩)
    (names : Named s)
    (ready : Ready (job p f req) (Static.begin f) s)
    (time : n ≤ req.budget.steps)
    (capacity : 1 + n ≤ req.budget.depth)
    (stock : n ≤ s.stock.length) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs req.oracle) p f
      req.budget n ((job p f req).cfg 0 [.block (machine.start xs)]) s) := by
  rcases completed (tick := 0) route (Nat.le_refl n) names ready capacity ⟨by rw [Nat.zero_add];exact time,stock⟩ with
    ⟨i,z,t,long,ran⟩|⟨m,tick,k,t,lo,ran,_,room,out⟩
  · obtain ⟨_,_,hit⟩ := Nested.cutoff (p := p) (f := f) (n := n) (req := req) ran long
    rw [hit];exact ⟨rfl,rfl⟩
  obtain ⟨x,tail,u,arg,site,loc,rest,rfl,place,live,exit⟩ := out
  have timeLeft : tick < req.budget.steps := by
    have cap : tick+(n-m) ≤ req.budget.steps := room.1
    omega
  obtain ⟨ans,done,_,_,_,value⟩ :=
    Early.finish (k := tail) (tick := tick) live exit place timeLeft (n-(m+1))
  obtain ⟨hist,choices,_,run⟩ := Fork.finish ran done
  rw [show m+(n-(m+1)+1) = n by omega] at run
  change drive machine (HostReserve.engine obs req.oracle) p f req.budget n _ s = _ at run
  rw [run]
  exact value

theorem progress (index : p.fns[req.fid]? = some f)
    (ok : inspect p f patience depth = some ())
    (cap : 1 + req.fuel ≤ req.budget.depth)
    (init : Raw.beginAt machine p req.fid = some c)
    (prep : Calls.prepare p f req.args = some store)
    (named : store.every label = true) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs req.oracle)
      p f req.budget req.fuel c (HostBox.start req f store)) := by
  obtain ⟨decl,code,body,scanOk⟩ := member ok
  let large := {req with budget := {req.budget with steps := req.budget.steps + req.fuel}}
  let j := job p f large
  let data := HostBox.start large f store
  have initial : Raw.beginAt machine p req.fid = some (j.cfg 0 [.block (machine.start code)]) := by
    simp only [Raw.beginAt,index,body,Option.bind_eq_bind,Option.bind_some];rfl
  cases Option.some.inj (init.symm.trans initial)
  obtain ⟨active,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep large.budget req.input
  have positive : 0 < large.budget.depth := by change 0 < req.budget.depth;omega
  have sync : Calls.Synced large.budget (j.cfg 0 [.block (machine.start code)]) data.host.calls :=
    Calls.bootSynced positive initial
  have ready : Ready j (Static.begin f) data := ⟨decl,active,frame,long,sync⟩
  have stockLength : data.stock.length = large.fuel := List.length_range'
  have run := returned (req := large) (s := data) (n := req.fuel)
    (scanned j req.fuel patience depth scanOk) named ready (Nat.le_add_left _ _) cap
    (by rw [stockLength];exact Nat.le_refl _)
  have time : req.budget.steps ≤ large.budget.steps := Nat.le_add_right _ _
  rcases StepBudget.compare (cur := machine) (eng := HostReserve.engine obs req.oracle)
    (p := p) (f := f) (c := j.cfg 0 [.block (machine.start code)])
    (s := HostBox.start req f store) (n := req.fuel) time rfl with same | ⟨_,_,cut⟩
  · rw [same];exact run
  rw [cut];exact ⟨rfl,rfl⟩

theorem generated {input : VC.Input} (index : p.fns[input.fid]? = some f)
    (ok : inspect p f patience depth = some ()) (args : Static.Admissible p f input.args)
    (names : input.args.all (Full.Value.every label) = true)
    (cap : 1 + input.fuel ≤ input.budget.depth) :
    VC.conditions p input obs true post := by
  obtain ⟨decl,code,body,_⟩ := member ok
  let c : Config Window := ⟨Raw.start machine input.fid code,[],0⟩
  have init : Raw.beginAt machine p input.fid = some c := by
    simp only [Raw.beginAt,index,body,Option.bind_eq_bind,Option.bind_some];rfl
  have prep := StaticFlow.initialized decl args
  refine ⟨by omega,f,c,_,index,init,prep,VC.every.mpr ?_⟩
  intro oracle tape
  apply progress (req := VC.actual input oracle tape) index ok cap init prep
  apply (StaticVec.unpack (p := p) (f := f) (args := input.args) ?_).2
  simp only [StaticVec.arguments,names,guard,ite_true,Option.bind_eq_bind]
  exact prep

#print axioms completed
#print axioms returned
#print axioms progress
#print axioms generated
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
