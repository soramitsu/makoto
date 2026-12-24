import BranchChecked
import MemoryCallsRun

/-! Replace the next-PC computation at every step by the projected branch
helper, with the extracted memory calls supplying register and byte
updates. The input to this machine is only its actual state. In particular
the sequence of direction choices is a result, never a steering input. -/
namespace NiuePay.BranchHelper
open Trajectory
open Trajectory.Dispatch (Origin)
open Trajectory.Flat (layout boot)
open RetailDecode (Effect Memory)
open Trajectory.RetailTrajectory (table sourceRows)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def select (o : Origin) (s : Flat.State) (w : Nat) : Option Request := do
  if SailControl.isBranch w then
    let req ← Body.request o w
    let .branch p ← Body.action s.pc req | none
    let t ← Effects.lookup req
    ordered o (inflate s.regs) s.pc p t
  else return .fall

def issue (m : Model) (o : Origin) (lse dev : Flat.State → Bool) (s : Flat.State) (h : State) :
    Option (Flat.State × State × Option Nat) := do
  let t ← MemoryCalls.step o lse dev s
  let w ← Flat.fetch s.bytes s.pc
  let req ← select o s w
  let v ← step m profile64 h req
  return ({ t with pc := v.state.pc },v.state,v.announced)

theorem chosen {s : Flat.State} {w : Nat} {e : Effect}
    (read : Flat.fetch s.bytes s.pc = some w)
    (site : (s.pc,w) ∈ HiddenRegisters.sites)
    (exec : RetailDecode.execute (inflate s.regs) s.bytes s.pc w = some e)
    (fits : e.next < 2^64) :
    ∃ q, Normal q ∧ next s.pc q = e.next ∧ ∀ o, select o s w = some q := by
  by_cases b : SailControl.isBranch w = true
  · obtain ⟨req,p,t,q,asked,act,hit,events,norm,pc,_⟩ := covered site b _ _ exec fits
    refine ⟨q,norm,pc,?_⟩
    intro o
    simp only [select,b,if_true,asked,act,hit,bind,Option.bind_some,(events o).2]
  · have independent : Prefix.independent s = some e := by
      simpa only [Prefix.independent,read,bind,Option.bind_some]
    obtain ⟨w',_,_,_,rw',_,_,_,_,_,_,route⟩ := Prefix.retire read site independent
    have eq : w' = w := Option.some.inj (rw'.symm.trans read)
    subst w'
    simp [Prefix.Routed,Prefix.edges,b] at route
    exact ⟨.fall,True.intro,route.symm,by intro o; simp [select,b]⟩

variable {o : Origin} {img : Image} {i n : Nat} {x y : Machine}

theorem located (ok : projected o img i x = some y) : SailPath.located x.1.pc = true := by
  apply Classical.byContradiction
  intro bad
  simp [projected,guard,bad,failure] at ok

theorem one (edge : projected o img i x = some y) (fits : y.1.pc < 2^64) :
    ∃ q, Normal q ∧ ∀ m, Valid m → ∀ a lse dev extra h, h.pc = x.1.pc →
      ∃ v : Result, step m profile64 h q = some v ∧ v.state.pc = y.1.pc ∧
        issue m a lse dev (layout img extra x) h = some (layout img extra y,v.state,v.announced) := by
  obtain ⟨e,safe,record⟩ := Flat.retired edge
  have site := Dispatch.loaded (located edge)
  let w := RetailTrace.word RetailTraceData.pages x.1.pc
  have read (extra : Memory) : Flat.fetch (layout img extra x).bytes (layout img extra x).pc =
      some w := Flat.fetched (located edge)
  have pc : e.next = y.1.pc := congrArg Flat.State.pc (Flat.commitEq safe img (fun _ => none))
  have fit : e.next < 2^64 := pc.symm ▸ fits
  let z : Memory := fun _ => none
  have exec := record .sail z
  simp only [Flat.effect,read,bind,Option.bind_some] at exec
  have current : ((layout img z x).pc, w) ∈ HiddenRegisters.sites := site
  rw [Dispatch.faithful _ _ _ current] at exec
  obtain ⟨q,norm,nxt,sel⟩ := chosen (read z) site exec fit
  refine ⟨q,norm,?_⟩
  intro m valid a lse dev extra h start
  have selected : select a (layout img extra x) w = some q := sel a
  have dest : next h.pc q = y.1.pc := by rw [start]; exact nxt.trans pc
  obtain ⟨v,action,addr⟩ := retired m valid h q (dest.symm ▸ fits)
  have endPc := addr.trans dest
  refine ⟨v,action,endPc,?_⟩
  simp only [issue,MemoryCalls.simulation a lse dev edge,read,selected,
    action,bind,Option.bind_some,Option.pure_def,endPc]
  rfl

#print axioms chosen
#print axioms one

def drive (m : Model) (a : Origin) (lse dev : Flat.State → Bool) :
    Nat → Flat.State → State → Option (Flat.State × State × List (Option Nat))
  | 0, s, h => some (s,h,[])
  | k+1, s, h => do
    let (t,v,ev) ← issue m a lse dev s h
    let (u,z,es) ← drive m a lse dev k t v
    return (u,z,ev::es)

theorem bound (ok : Trajectory.run (projected o img) n i x = some y)
    (fits : y.1.pc < 2^64) : x.1.pc < 2^64 := by
  cases n with
  | zero =>
    change some x = some y at ok
    cases ok
    exact fits
  | succ n =>
    change (projected o img i x).bind (Trajectory.run (projected o img) n (i+1)) = some y at ok
    obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp ok
    have small : HiddenRegisters.sites.all (fun v => decide (v.1 < 2^64)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp small _ (Dispatch.loaded (located first)))

theorem transfer (ok : Trajectory.run (projected o img) n i x = some y)
    (fits : y.1.pc < 2^64) :
    ∃ rs : List Request, rs.length = n ∧ (∀ q ∈ rs, Normal q) ∧
      ∀ m, Valid m → ∀ a lse dev extra h, h.pc = x.1.pc →
        ∃ v ev, run m profile64 rs h = some (v,ev) ∧ v.pc = y.1.pc ∧
          drive m a lse dev n (layout img extra x) h = some (layout img extra y,v,ev) := by
  induction n generalizing x i with
  | zero =>
    change some x = some y at ok
    cases ok
    exact ⟨[],rfl,by simp,fun _ _ _ _ _ _ h pc => ⟨h,[],rfl,pc,rfl⟩⟩
  | succ n ih =>
    change (projected o img i x).bind (Trajectory.run (projected o img) n (i+1)) = some y at ok
    obtain ⟨u,edge,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,norm,issued⟩ := one edge (bound rest fits)
    obtain ⟨rs,len,normal,more⟩ := ih rest
    refine ⟨q::rs,by simp [len],?_,?_⟩
    · intro p hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact norm
      exact normal _ later
    intro m valid a lse dev extra h pc
    obtain ⟨v,first,addr,live⟩ := issued m valid a lse dev extra h pc
    obtain ⟨t,events,last,done,result⟩ := more m valid a lse dev extra v.state addr
    refine ⟨t,v.announced::events,?_,done,?_⟩ <;>
      simp only [run,drive,first,last,live,result,bind,Option.bind_some,Option.pure_def]

theorem retail :
    RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
    ∃ t : Machine, t.1.pc = 0x340000000 ∧
      (∀ extra, (∀ k, ¬ Flat.reserved k → (layout table extra t).bytes k = (boot extra).bytes k) ∧
        ∀ j : Fin 96, (layout table extra t).bytes (SailEntry.destination+j.val) =
          some (RetailResult.byteAt
            (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) j.val).toNat) ∧
      ∃ rs : List Request, rs.length = 20069979 ∧ (∀ q ∈ rs, Normal q) ∧
        ∀ m, Valid m → ∀ a lse dev extra h, h.pc = (boot extra).pc →
          ∃ v ev, run m profile64 rs h = some (v,ev) ∧ v.pc = 0x340000000 ∧
            drive m a lse dev 20069979 (boot extra) h = some (layout table extra t,v,ev) := by
  obtain ⟨checked,t,pc,all⟩ := Flat.retail
  obtain ⟨u,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  have same (extra : Memory) : layout table extra u = layout table extra t :=
    Option.some.inj ((Flat.trajectory .sail ok extra).symm.trans (all .sail extra).1)
  have stop : u.1.pc = 0x340000000 :=
    (congrArg Flat.State.pc (same (fun _ => none))).trans pc
  have fits : u.1.pc < 2^64 := by rw [stop]; decide
  obtain ⟨rs,len,normal,exec⟩ := transfer ok fits
  refine ⟨checked,t,pc,fun extra => (all .sail extra).2,rs,len,normal,?_⟩
  intro m valid a lse dev extra h start
  obtain ⟨v,ev,r,finish,ran⟩ := exec m valid a lse dev extra h start
  exact ⟨v,ev,r,finish.trans stop,(same extra) ▸ ran⟩

#print axioms bound
#print axioms transfer
#print axioms retail
end NiuePay.BranchHelper

namespace NiuePay.BranchHelper
open Trajectory
open Trajectory.Flat (layout boot reserved)
open Trajectory.RetailTrajectory (table sourceRows)
open RetailDecode (Memory)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def opened (pc : Nat) (k : Kind) (last : Bool) : State := ⟨pc,k,true,false,last⟩

theorem afterReset (pc : Nat) (last : Bool) (qs : List Request)
    (nonempty : qs ≠ []) (normal : ∀ q ∈ qs, Normal q) :
    ∃ v z events, run original profile64 qs (opened pc .call last) = some (v,events) ∧
      run recent profile64 qs (opened pc .reset last) = some (z,events) ∧ Visible v z := by
  have enterEq (q : Request) :
      step recent profile64 (opened pc .reset last) q =
      step recent profile64 (opened pc .unknown last) q := by cases q <;> rfl
  have startEq : run recent profile64 qs (opened pc .reset last) =
      run recent profile64 qs (opened pc .unknown last) := by
    cases qs with
    | nil => contradiction
    | cons q qs => rw [run,run,enterEq]
  rw [startEq]
  exact sequence originalValid recentValid profile64 (by simp [Visible,opened]) qs normal

/-- All three projected machines start at the same entry in the
post-reset profile. Memory modes may vary independently with state.
The event list is generated from the inner transfers and branch calls. -/
theorem combined (last : Bool) :
    RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
    ∃ t : Machine, ∃ v z events, Visible v z ∧ t.1.pc = 0x340000000 ∧
      ∀ extra : Memory,
        (∀ k, ¬ reserved k → (layout table extra t).bytes k = (boot extra).bytes k) ∧
        (∀ j : Fin 96, (layout table extra t).bytes (SailEntry.destination+j.val) =
          some (RetailResult.byteAt
            (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) j.val).toNat) ∧
        ∀ lse dev, let s := boot extra
          drive original .generated lse dev 20069979 s (opened s.pc .call last) =
            some (layout table extra t,v,events) ∧
          drive recent .sail lse dev 20069979 s (opened s.pc .reset last) =
            some (layout table extra t,z,events) ∧
          drive candidate .generated lse dev 20069979 s (opened s.pc .reset last) =
            some (layout table extra t,z,events) := by
  obtain ⟨checked,t,pc,output,qs,len,normal,all⟩ := retail
  have nonempty : qs ≠ [] := by
    intro h
    rw [h] at len
    contradiction
  obtain ⟨v,z,events,old,new,same⟩ := afterReset Trajectory.start.1.pc last qs nonempty normal
  refine ⟨checked,t,v,z,events,same,pc,?_⟩
  intro extra
  refine ⟨(output extra).1,(output extra).2,?_⟩
  intro lse dev
  have identifies (m : Model) (valid : Valid m) (o : Dispatch.Origin) (k : Kind)
      (u : State) (observed : run m profile64 qs (opened Trajectory.start.1.pc k last) =
        some (u,events)) :
      drive m o lse dev 20069979 (boot extra) (opened (boot extra).pc k last) =
        some (layout table extra t,u,events) := by
    obtain ⟨v,ev,seen,_,ran⟩ := all m valid o lse dev extra (opened (boot extra).pc k last) rfl
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans observed))
    exact ran
  exact ⟨identifies _ originalValid _ _ _ old, identifies _ recentValid _ _ _ new,
    identifies _ candidateValid _ _ _ (adjusted ▸ new)⟩

#print axioms afterReset
#print axioms combined
end NiuePay.BranchHelper
