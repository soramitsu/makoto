import HostHeapBorrowScan

/-! Check a finite table once. Soundness for recursive targets
    follows by induction on fuel, independently of scan depth.
    A run may use a return from any reachable stack of loops. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def inspect (p : Schema.Program) (ids : List Nat) (patience depth : Nat) (f : Func) :
    Option Unit := do
  guard (Calls.declared p f)
  let code ← f.body
  let out ← scan p f ids patience depth (Static.begin f) code
  guard (out.next.isNone && out.exits.isEmpty)

def check (p : Schema.Program) (ids : List Nat) (patience depth : Nat) : Bool :=
  ids.all fun i => match p.fns[i]? with
    | some f => (inspect p ids patience depth f).isSome
    | none => false

variable {p : Schema.Program} {ids : List Nat} {patience depth n i : Nat} {g : Func}

theorem member (ok : check p ids patience depth = true)
    (mem : i ∈ ids) (index : p.fns[i]? = some g) :
    Calls.declared p g = true ∧
    ∃ code, g.body = some code ∧ scan p g ids patience depth (Static.begin g) code = some ⟨none,[]⟩ := by
  unfold check at ok
  have pass := List.all_eq_true.mp ok i mem
  rw [index] at pass
  change (inspect p ids patience depth g).isSome = true at pass
  obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp pass
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at pass
  obtain ⟨_,decl,code,found,⟨_,_⟩,ran,noneNext,noExits⟩ := pass
  cases noneNext
  cases noExits
  exact ⟨decl,code,found,ran⟩

theorem checked (obs : Obs) (ok : check p ids patience depth = true) (n : Nat) :
    Issued obs p ids n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i g mem index
    obtain ⟨decl,code,body,ran⟩ := member ok mem index
    refine ⟨decl,code,body,?_⟩
    intro child program owner
    subst p g
    cases n with
    | zero => exact exhausted
    | succ d => exact scanned child (ih d (by omega)) patience depth ran

#print axioms member
#print axioms checked

variable {obs : Obs} {f : Func} {req : HostBox.Request obs}
    {c : Config Window} {s : Memory obs} {store : Store}

theorem finishRoot {xs : Block}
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
  obtain ⟨_,x,tail,u,arg,site,loc,rest,rfl,place,live,exit⟩ := out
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
    (ok : Function obs p f req.fuel)
    (cap : 1 + req.fuel ≤ req.budget.depth)
    (init : Raw.beginAt machine p req.fid = some c)
    (prep : Calls.prepare p f req.args = some store)
    (named : store.every label = true) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs req.oracle)
      p f req.budget req.fuel c (HostBox.start req f store)) := by
  obtain ⟨decl,code,body,scanOk⟩ := id ok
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
  have run := finishRoot (req := large) (s := data) (n := req.fuel)
    (scanOk j rfl rfl) named ready (Nat.le_add_left _ _) cap
    (by rw [stockLength];exact Nat.le_refl _)
  have time : req.budget.steps ≤ large.budget.steps := Nat.le_add_right _ _
  rcases StepBudget.compare (cur := machine) (eng := HostReserve.engine obs req.oracle)
    (p := p) (f := f) (c := j.cfg 0 [.block (machine.start code)])
    (s := HostBox.start req f store) (n := req.fuel) time rfl with same | ⟨_,_,cut⟩
  · rw [same];exact run
  rw [cut];exact ⟨rfl,rfl⟩

theorem generated {input : VC.Input} (index : p.fns[input.fid]? = some f)
    (ok : Function obs p f input.fuel) (args : Static.Admissible p f input.args)
    (names : input.args.all (Full.Value.every label) = true)
    (cap : 1 + input.fuel ≤ input.budget.depth) :
    VC.conditions p input obs true post := by
  obtain ⟨decl,code,body,_⟩ := id ok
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

#print axioms finishRoot
#print axioms progress
#print axioms generated
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
