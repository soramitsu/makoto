import HostHeapAcyclicFinish

/-! The checked control cost rules out the unfinished-prefix case in the
    loan proof. This produces an actual successful execution for every
    allocation choice, from an arbitrary starting cursor. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {f : Func}
    {obs : Obs} {req : HostBox.Request obs} {code : Block} {n d : Nat}

def budget (n : Nat) : Raw.Budget := ⟨n+1,n+2⟩

theorem completed {s : Memory obs} (shape : cost p d code = some n)
    (route : Borrow.Runs (n+1) (job p f req) (Static.begin f) code ⟨none,[]⟩)
    (names : Named s) (ready : Ready (job p f req) (Static.begin f) s)
    (claims : Clauses p f req.args) (time : n+1 ≤ req.budget.steps)
    (depth : n+2 ≤ req.budget.depth) (fuel : n+1 ≤ req.fuel) (stock : n+1 ≤ s.stock.length) :
    ∃ out, drive machine (HostReserve.engine obs req.oracle) p f req.budget req.fuel
       ⟨Raw.start machine req.fid code,[],0⟩ s = .success out ∧
       Raw.Full.Goal.Promises p f req.args out.memory.host.calls.live.store out.value := by
  have cap : (job p f req).saved.length + 1 + (n+1) ≤ req.budget.depth := by
    change 0 + 1 + (n+1) ≤ _
    omega
  have room : Room (job p f req) 0 s (n+1) := ⟨by rw [Nat.zero_add];exact time,stock⟩
  rcases Borrow.completed route (Nat.le_refl _) names ready cap room with
    ⟨i,z,t,long,ran⟩|⟨m,tick,k,t,lo,ran,_,remaining,out⟩
  · have shorter := bounded (fid := req.fid) shape ran
    omega
  obtain ⟨_,x,tail,u,arg,site,loc,rest,rfl,place,live,exit⟩ := out
  have timeLeft : tick < req.budget.steps := by
    have held : tick+(n+1-m) ≤ req.budget.steps := remaining.1
    omega
  obtain ⟨ans,done,value⟩ :=
    finish (k := tail) (tick := tick) claims live exit place timeLeft (req.fuel-(m+1))
  obtain ⟨hist,choices,_,run⟩ := Fork.finish ran done
  rw [show m+(req.fuel-(m+1)+1) = req.fuel by omega] at run
  exact ⟨_,run,value⟩

/-- A checked argument tree can provide its backing names directly, including
    for vectors inside records, slices and other vectors. -/
theorem executesNamed (index : p.fns[req.fid]? = some f) (fn : f.body = some code)
    (shape : cost p d code = some n) (ok : Borrow.Function obs p f (n+1))
    (good : Static.Admissible p f req.args)
    (labels : req.args.all (Full.Value.every label) = true)
    (claims : Clauses p f req.args) (time : n+1 ≤ req.budget.steps)
    (depth : n+2 ≤ req.budget.depth) (fuel : n+1 ≤ req.fuel) :
    ∃ out, HostReserve.enter p req = .success out ∧
       Raw.Full.Goal.Promises p f req.args out.memory.host.calls.live.store out.value := by
  obtain ⟨decl,body,actual,scan⟩ := ok
  cases Option.some.inj (fn.symm.trans actual)
  let c : Config Window := ⟨Raw.start machine req.fid code,[],0⟩
  let store : Store := ⟨req.args ++ List.replicate (f.locals.length - req.args.length) Full.empty,[],[]⟩
  have start : beginAt machine p req.fid = some c := by simp [beginAt,index,fn,c]
  have prep : Calls.prepare p f req.args = some store := StaticFlow.initialized decl good
  let s := HostBox.start req f store
  have pos : 0 < req.budget.depth := by omega
  obtain ⟨active,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep req.budget req.input
  have sync : Calls.Synced req.budget c s.host.calls := Calls.bootSynced pos start
  have ready : Ready (job p f req) (Static.begin f) s :=
    ⟨decl,active,frame,long,sync⟩
  have names : Named s := by
    apply (StaticVec.unpack (p := p) (f := f) (args := req.args) (s := store) ?_).2
    simp only [StaticVec.arguments,labels,guard,ite_true,Option.bind_eq_bind]
    exact prep
  have count : s.stock.length = req.fuel := List.length_range'
  simp only [HostReserve.enter,Nat.ne_of_gt pos,ite_false,index,start,prep]
  exact completed shape (scan _ rfl rfl) names ready claims time depth fuel (Nat.le_trans fuel (Nat.le_of_eq count.symm))

theorem executes (index : p.fns[req.fid]? = some f) (fn : f.body = some code)
    (shape : cost p d code = some n) (ok : Borrow.Function obs p f (n+1))
    (good : Static.Admissible p f req.args) (types : signature p f = true)
    (claims : Clauses p f req.args) (time : n+1 ≤ req.budget.steps)
    (depth : n+2 ≤ req.budget.depth) (fuel : n+1 ≤ req.fuel) :
    ∃ out, HostReserve.enter p req = .success out ∧
       Raw.Full.Goal.Promises p f req.args out.memory.host.calls.live.store out.value :=
  executesNamed index fn shape ok good (arguments types good) claims time depth fuel

#print axioms completed
#print axioms executesNamed
#print axioms executes
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
