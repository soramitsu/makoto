import BranchOperandsRun

/-! Determine the raw branch kind at the return to the caller. The PC is
outside both the surveyed sites and all direct and fall-through exits.
Consequently the last request must use the architectural link register. -/
namespace NiuePay.BranchHalt
open Trajectory
open Trajectory.Dispatch (Origin)
open Trajectory.Flat (layout boot)
open Trajectory.RetailTrajectory (table)
open RetailDecode (Memory Effect)
open BranchHelper
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem exitRequest {s : Flat.State} {w : Nat} {e : Effect}
    (read : Flat.fetch s.bytes s.pc = some w)
    (site : (s.pc,w) ∈ HiddenRegisters.sites)
    (exec : RetailDecode.execute (inflate s.regs) s.bytes s.pc w = some e)
    (outside : e.next ∉ HiddenRegisters.sites.map Prod.fst)
    (indirect : e.next ∉ Prefix.destinations) (a : Origin) :
    select a s w = some (.branch e.next .ret) ∧ e.next = inflate s.regs 30 := by
  have independent : Prefix.independent s = some e := by
    simpa only [Prefix.independent,read,bind,Option.bind_some]
  obtain ⟨u,_,_,_,read',_,_,_,_,_,_,routed⟩ := Prefix.retire read site independent
  cases Option.some.inj (read'.symm.trans read)
  obtain ⟨reg,addr⟩ := (Prefix.leaving site routed outside).resolve_left indirect
  have branch : SailControl.isBranch w = true := by
    apply Classical.byContradiction
    intro h
    simp [Prefix.edges,h] at reg
  have ret : SailControl.fromSource s.pc w = some .ret := by
    simp only [Prefix.edges,branch,if_true] at reg
    cases eq : SailControl.fromSource s.pc w with
    | none => simp [eq] at reg
    | some p => cases p <;> first | rfl | simp [eq] at reg
  obtain ⟨req,act,asked,hit,expected⟩ := Body.agreement site
  rw [Body.expected,if_pos branch,ret,Option.map_some] at expected
  cases expected
  obtain ⟨t,seen,_⟩ := Effects.reached site (asked .sail)
  obtain ⟨small,plan⟩ := BranchCalls.raw _ _ _ hit
  have tree := BranchCalls.shape _ _ _ _ small seen plan
  subst t
  refine ⟨?_,addr⟩
  simp only [select,branch,if_true,asked,hit,seen,bind,Option.bind_some,
    lastEvent _ _ _ _ (BranchCalls.valid _ _ _ plan),addr]
  rfl

variable {o : Origin} {img : Image} {i n : Nat} {x y : Machine}

theorem lastSelector (edge : projected o img i x = some y) (halt : y.1.pc = 0x340000000)
    (a : Origin) (extra : Memory) :
    let s := layout img extra x
    (Flat.fetch s.bytes s.pc).bind (select a s) = some (.branch 0x340000000 .ret) ∧
      inflate s.regs 30 = 0x340000000 := by
  obtain ⟨e,safe,record⟩ := Flat.retired edge
  let w := RetailTrace.word RetailTraceData.pages x.1.pc
  have read : Flat.fetch (layout img extra x).bytes (layout img extra x).pc =
      some w := Flat.fetched (located edge)
  have stop : e.next = 0x340000000 :=
    (congrArg Flat.State.pc (Flat.commitEq safe img extra)).trans halt
  have exec := record .sail extra
  simp only [Flat.effect,read,bind,Option.bind_some] at exec
  have site : ((layout img extra x).pc,w) ∈ HiddenRegisters.sites := Dispatch.loaded (located edge)
  rw [Dispatch.faithful _ _ _ site] at exec
  have out : e.next ∉ HiddenRegisters.sites.map Prod.fst := by
    rw [stop,← SailPath.location]
    decide +kernel
  obtain ⟨chosen,link⟩ := exitRequest read site exec out (by rw [stop]; decide +kernel) a
  simp only [read,Option.bind_some,chosen,← stop,link,and_self]

#print axioms exitRequest
#print axioms lastSelector

private theorem kept {m : Model} {s : State} {q : Request} {v : Result}
    (old : m.hint = false) (reset : m.reset = false)
    (ok : step m profile64 s q = some v) : v.state.kind = s.kind := by
  cases q with
  | fall => cases ok; simp [BranchHelper.enter,reset]
  | branch x k =>
    simp only [BranchHelper.step,bind] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    simp [old,BranchHelper.enter,reset]

private theorem finalStep {m : Model} {a : Origin} {lse dev : Flat.State → Bool}
    {s t : Flat.State} {h z : State} {ev : Option Nat}
    (reset : m.hint = false → m.reset = false)
    (ret : (Flat.fetch s.bytes s.pc).bind (select a s) = some (.branch 0x340000000 .ret))
    (ok : issue m a lse dev s h = some (t,z,ev)) :
    z.kind = if m.hint then .ret else h.kind := by
  obtain ⟨w,read,chosen⟩ := Option.bind_eq_some_iff.mp ret
  simp only [issue,read,chosen,bind,Option.bind_some] at ok
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,action,eq⟩ := Option.bind_eq_some_iff.mp out
  cases eq
  cases yes : m.hint with
  | false => exact kept yes (reset yes) action
  | true =>
    simp only [BranchHelper.step,bind] at action
    obtain ⟨_,_,vEq⟩ := Option.bind_eq_some_iff.mp action
    cases vEq
    simp [yes]

/-- For every positive-length projected run reaching the retail return
address, the old model retains the incoming kind. The newer one records
a return, even if control reached the last site via a different path. -/
theorem landing (ok : Trajectory.run (projected o img) n i x = some y) (pos : 0 < n)
    (halt : y.1.pc = 0x340000000) (m : Model) (valid : Valid m)
    (reset : m.hint = false → m.reset = false) (a : Origin)
    (lse dev : Flat.State → Bool) (extra : Memory) (h : State) (start : h.pc = x.1.pc)
    {t : Flat.State} {z : State} {events : List (Option Nat)}
    (ran : drive m a lse dev n (layout img extra x) h = some (t,z,events)) :
    z.kind = if m.hint then .ret else h.kind := by
  have fits : y.1.pc < 2^64 := by rw [halt]; decide
  induction n generalizing x i h events with
  | zero => contradiction
  | succ n ih =>
    change (projected o img i x).bind (Trajectory.run (projected o img) n (i+1)) = some y at ok
    obtain ⟨u,edge,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,_,issued⟩ := one edge (bound rest fits)
    obtain ⟨v,act,addr,live⟩ := issued m valid a lse dev extra h start
    rw [drive,live] at ran
    simp only [bind,Option.bind_some] at ran
    obtain ⟨⟨t',z',es⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp ran
    cases eq
    by_cases empty : n = 0
    · subst n
      change some u = some y at rest
      cases rest
      rw [drive] at tail
      cases tail
      exact finalStep reset (lastSelector edge halt a extra).1 live
    · rw [ih rest (Nat.pos_of_ne_zero empty) v.state addr tail]
      cases yes : m.hint with
      | false => exact kept yes (reset yes) act
      | true => rfl

#print axioms landing

theorem operandKind (ok : Trajectory.run (projected o img) n i x = some y) (pos : 0 < n)
    (halt : y.1.pc = 0x340000000) (m : Model) (valid : Valid m)
    (reset : m.hint = false → m.reset = false) (a : Origin)
    (lse dev : Flat.State → Bool) (extra : Memory) (h : State) (start : h.pc = x.1.pc)
    {t : Flat.State} {z : State} {events : List (Option Nat)}
    (ran : BranchOperands.drive m a lse dev n (layout img extra x) h = some (t,z,events)) :
    z.kind = if m.hint then .ret else h.kind := by
  have fits : y.1.pc < 2^64 := by rw [halt]; decide
  rw [BranchOperands.driveEq ok fits m valid a lse dev extra h start] at ran
  exact landing ok pos halt m valid reset a lse dev extra h start ran

#print axioms operandKind
set_option maxHeartbeats 2500000

/-- The two observed projections cannot agree on the full terminal state.
For all surrounding memory and feature choices the final flat state and
all announcements agree, but the kinds are DIRCALL and RET respectively. -/
theorem retail (last : Bool) :
    ∃ t : Machine, ∃ v z events, Visible v z ∧ v.kind = .call ∧ z.kind = .ret ∧
      v ≠ z ∧ t.1.pc = 0x340000000 ∧ ∀ extra : Memory, ∀ lse dev, let s := boot extra
        BranchOperands.drive original .generated lse dev 20069979 s (opened s.pc .call last) =
          some (layout table extra t,v,events) ∧
        BranchOperands.drive recent .sail lse dev 20069979 s (opened s.pc .reset last) =
          some (layout table extra t,z,events) ∧
        BranchOperands.drive candidate .generated lse dev 20069979 s (opened s.pc .reset last) =
          some (layout table extra t,z,events) := by
  obtain ⟨_,t,v,z,events,vis,pc,all⟩ := BranchOperands.retail last
  obtain ⟨u,ok,_⟩ := Option.map_eq_some_iff.mp (RetailTrajectory.agreement .sail).2
  obtain ⟨_,r,stop,ran⟩ := Flat.retail
  let empty : Memory := fun _ => none
  have same : layout table empty u = layout table empty r :=
    Option.some.inj ((Flat.trajectory .sail ok _).symm.trans (ran .sail _).1)
  have halt : u.1.pc = 0x340000000 := (congrArg Flat.State.pc same).trans stop
  let off : Flat.State → Bool := fun _ => false
  obtain ⟨old,new,_⟩ := (all empty).2.2 off off
  have left : v.kind = .call :=
    operandKind ok (by decide) halt original originalValid (fun _ => rfl) .generated off off
      empty (opened (boot empty).pc .call last) rfl (t := layout table empty t) (z := v)
      (events := events) old
  have right : z.kind = .ret :=
    operandKind ok (by decide) halt recent recentValid (by decide) .sail off off
      empty (opened (boot empty).pc .reset last) rfl (t := layout table empty t) (z := z)
      (events := events) new
  refine ⟨t,v,z,events,vis,left,right,?_,pc,fun extra => (all extra).2.2⟩
  intro eq
  exact Kind.noConfusion (left.symm.trans ((congrArg State.kind eq).trans right))

#print axioms retail
end NiuePay.BranchHalt
