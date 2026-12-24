import BranchOperandsBound

/-! The branch path fetches the actual instruction and uses only the
expression interpreter and the branch helper. A missing operand program
or malformed event list fails the step. -/
namespace NiuePay.BranchOperands
open Trajectory
open Trajectory.Dispatch (Origin)
open Trajectory.Flat (layout boot reserved)
open Trajectory.RetailTrajectory (table sourceRows)
open RetailDecode (Memory)
open BranchHelper (State Model Valid profile64 opened original recent candidate Visible)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def issue (m : Model) (a : Origin) (lse dev : Flat.State → Bool) (s : Flat.State) (h : State) :
    Option (Flat.State × State × Option Nat) := do
  let w ← Flat.fetch s.bytes s.pc
  if SailControl.isBranch w then
    let es ← live a s w
    let e ← BranchCalls.retire s.pc es
    let q ← BranchHelper.request es.getLast?
    let v ← BranchHelper.step m profile64 h q
    return ({ Flat.commit s e with pc := v.state.pc },v.state,v.announced)
  else
    BranchHelper.issue m a lse dev s h

variable {o : Origin} {img : Image} {i n : Nat} {x y : Machine}

theorem sameIssue (edge : projected o img i x = some y) (fits : y.1.pc < 2^64)
    (m : Model) (a : Origin) (lse dev : Flat.State → Bool) (extra : Memory) (h : State) :
    issue m a lse dev (layout img extra x) h =
    BranchHelper.issue m a lse dev (layout img extra x) h := by
  let w := RetailTrace.word RetailTraceData.pages x.1.pc
  have read : Flat.fetch (layout img extra x).bytes (layout img extra x).pc =
      some w := Flat.fetched (BranchHelper.located edge)
  simp only [issue,read,bind,Option.bind_some]
  split
  · rename_i branch
    obtain ⟨e,safe,record⟩ := Flat.retired edge
    have commit := Flat.commitEq safe img extra
    have pc : e.next = y.1.pc := congrArg Flat.State.pc commit
    have exec := record .sail extra
    simp only [Flat.effect,read,bind,Option.bind_some] at exec
    have site : ((layout img extra x).pc,w) ∈ HiddenRegisters.sites :=
      Dispatch.loaded (BranchHelper.located edge)
    rw [Dispatch.faithful _ _ _ site] at exec
    obtain ⟨q,_,_,events⟩ := binding site branch exec (pc.symm ▸ fits)
    obtain ⟨es,seen,retired,req,selected⟩ := events a
    simp only [BranchHelper.issue,MemoryCalls.simulation a lse dev edge,read,selected,
      seen,retired,req,bind,Option.bind_some,commit]
  · rfl

def drive (m : Model) (a : Origin) (lse dev : Flat.State → Bool) :
    Nat → Flat.State → State → Option (Flat.State × State × List (Option Nat))
  | 0, s, h => some (s,h,[])
  | k+1, s, h => do
    let (t,v,ev) ← issue m a lse dev s h
    let (u,z,es) ← drive m a lse dev k t v
    return (u,z,ev::es)

theorem driveEq (ok : Trajectory.run (projected o img) n i x = some y)
    (fits : y.1.pc < 2^64) (m : Model) (valid : Valid m)
    (a : Origin) (lse dev : Flat.State → Bool) (extra : Memory) (h : State) (start : h.pc = x.1.pc) :
    drive m a lse dev n (layout img extra x) h =
    BranchHelper.drive m a lse dev n (layout img extra x) h := by
  induction n generalizing x i h with
  | zero => rfl
  | succ n ih =>
    change (projected o img i x).bind (Trajectory.run (projected o img) n (i+1)) = some y at ok
    obtain ⟨u,edge,rest⟩ := Option.bind_eq_some_iff.mp ok
    have inRange := BranchHelper.bound rest fits
    obtain ⟨q,_,issued⟩ := BranchHelper.one edge inRange
    obtain ⟨v,_,addr,live⟩ := issued m valid a lse dev extra h start
    simp only [drive,BranchHelper.drive,sameIssue edge inRange,live,bind,Option.bind_some,
      ih rest v.state addr]

#print axioms sameIssue
#print axioms driveEq

theorem retail (last : Bool) :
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
  obtain ⟨checked,t,v,z,ev,vis,pc,all⟩ := BranchHelper.combined last
  obtain ⟨u,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨_,r,stop,ran⟩ := Flat.retail
  have same : layout table (fun _ => none) u = layout table (fun _ => none) r :=
    Option.some.inj ((Flat.trajectory .sail ok _).symm.trans (ran .sail _).1)
  have halt : u.1.pc = 0x340000000 := (congrArg Flat.State.pc same).trans stop
  have fits : u.1.pc < 2^64 := by rw [halt]; decide
  refine ⟨checked,t,v,z,ev,vis,pc,?_⟩
  intro extra
  refine ⟨(all extra).1,(all extra).2.1,?_⟩
  intro lse dev
  have eq (m : Model) (valid : Valid m) (a : Origin) (k : BranchHelper.Kind) :
      drive m a lse dev 20069979 (boot extra) (opened (boot extra).pc k last) =
      BranchHelper.drive m a lse dev 20069979 (boot extra) (opened (boot extra).pc k last) :=
    driveEq ok fits m valid a lse dev extra _ rfl
  simpa only [eq _ BranchHelper.originalValid,eq _ BranchHelper.recentValid,
    eq _ BranchHelper.candidateValid] using (all extra).2.2 lse dev

#print axioms retail
end NiuePay.BranchOperands
