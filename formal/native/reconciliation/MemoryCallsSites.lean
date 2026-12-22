import MemoryCallsProof
import MemoryCallsAlignment
import MemoryCallsUXTX

/-! The extracted programs as executable replacements for successful
retail memory actions. Perform destination writes in source order, then
the SP writeback. The update function uses neither the reference effect
nor the plan, only the input state and the extracted program's trace. -/
namespace NiuePay.MemoryCalls
open SailFields (Call)
open SailMemory (Plan gather)
open RetailDecode (Registers Memory Effect Transfer updated cut)
open Trajectory
open Trajectory.Flat (State fetch commit layout boot Allowed reserved)
open Trajectory.Dispatch (Origin)
open Trajectory.RetailTrajectory (table sourceRows)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def sequential (r : Registers) (xs : Writes) : Registers :=
  xs.foldl (fun acc x => updated [x] acc) r

private theorem two (r : Registers) (i j v w : Nat) (apart : i ≠ j) :
    sequential r [(i,v),(j,w)] = updated [(i,v),(j,w)] r := by
  funext k
  by_cases h : i = k
  · subst k
    simp [sequential,updated,List.lookup_cons,beq_eq_false_iff_ne.mpr apart]
  · simp [sequential,updated,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem destinationOrder (r : Registers) (p : Plan) (v : Nat) (unique : distinct p = true) :
    sequential r (dest p v) = updated (dest p v) r := by
  have apart (s : p.store = false) (pair : p.pair = true) : p.d ≠ p.second := by
    simpa [distinct,s,pair] using unique
  cases st : p.store
  · cases pair : p.pair
    · cases simd : p.simd <;> simp only [dest,st,pair,simd,if_true,Bool.false_eq_true,if_false,
        List.append_nil,RetailDecode.putV,RetailDecode.putX]
      · split <;> rfl
      · rfl
    · cases simd : p.simd <;> simp only [dest,st,pair,simd,if_true,Bool.false_eq_true,if_false,
        RetailDecode.putV,RetailDecode.putX]
      · split <;> split <;> first | rfl | exact two _ _ _ _ _ (apart st pair)
      · exact two _ _ _ _ _ (by simpa using apart st pair)
  · simp only [dest,st,if_true]
    rfl

def applyTrace (s : State) (z : Trace) : State :=
  ⟨cut (s.pc+4) 64,flatten (sequential (inflate s.regs) (z.dest ++ z.base)),install s.bytes z.calls⟩

private theorem writeOrder (r : Registers) (p : Plan) (off : SailMemory.Offset) (v : Nat)
    (unique : distinct p = true) :
    sequential r (dest p v ++ writeback r p off) =
      updated (writeback r p off ++ dest p v) r := by
  change (dest p v ++ writeback r p off).foldl _ _ = _
  rw [List.foldl_append]
  change sequential (sequential r (dest p v)) (writeback r p off) = _
  rw [destinationOrder r p v unique]
  cases wb : p.writeback
  · simp only [writeback,wb,Bool.false_eq_true,if_false,List.nil_append]
    rfl
  · funext i
    by_cases h : p.n = i
    · subst i
      simp [writeback,wb,sequential,updated]
    · simp [writeback,wb,sequential,updated,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm h)]

def applySingles (env : Parts.Env) (s : State) (z : Trace) : State :=
  ⟨cut (s.pc+4) 64,flatten (sequential (inflate s.regs) (z.dest ++ z.base)),
    Parts.installAll env s.bytes z.calls⟩

def Detailed (env : Parts.Env) (s : State) (z : Trace) (t : Transfer) : Prop :=
  t.address+t.bytes ≤ 2^64 ∧ ∀ q ∈ z.calls,
    Parts.Sound s.bytes q ∧ t.address ≤ q.address ∧ q.address+q.bytes ≤ t.address+t.bytes ∧
    Parts.pieces env q.address q.bytes q.joint =
      Parts.subdivision (Parts.kind q.bytes q.joint) env.lse env.dev (q.address%16) ∧
    ∀ x ∈ Parts.calls env q,
      t.address ≤ x.address ∧ 0 < x.part.bytes ∧ x.address+x.part.bytes ≤ t.address+t.bytes ∧
      (t.store = false → gather s.bytes x.address x.part.bytes = some x.data)

private theorem packetRange (p : Plan) (lse : Bool) (t : Transfer)
    (size : t.bytes = width p) :
    ∀ q ∈ packets p (joint p lse) t,
      t.store = q.store ∧ t.address ≤ q.address ∧ q.address+q.bytes ≤ t.address+t.bytes := by
  unfold packets
  split
  · rename_i pair
    have yes := (Bool.and_eq_true _ _).mp pair |>.1
    simp only [width,yes,if_true] at size
    simp [size]
    omega
  · simp

def Exact (req : Call) (s : State) (e : Effect) : Prop :=
  ∀ t, e.data = some t → ∃ p ps,
    Body.action s.pc req = some (.mem p) ∧ lookup req = some ps ∧
    (∃ d, p.offset = some d ∧ ∀ c r, UXTX.offset c r d = some (cut (SailMemory.Offset.value r d) 64)) ∧
    (∀ lse big, (ps.generated.pick lse big).run (inflate s.regs) s.bytes =
      (ps.sail.pick lse big).run (inflate s.regs) s.bytes) ∧
    ∀ c lse, ∃ z, ((ps.side c).pick lse false).run (inflate s.regs) s.bytes = some z ∧
      z.calls = packets p (joint p lse) t ∧ z.writes = e.writes ∧
      applyTrace s z = commit s e ∧
      ∀ dev, let env : Parts.Env := ⟨c,lse,dev⟩
             Parts.drive env (inflate s.regs) s.bytes ((ps.side c).pick lse false) = some z ∧
             applySingles env s z = commit s e ∧ Detailed env s z t

private theorem shape {a : Body.Action} {r : Registers} {m : Memory} {pc : Nat}
    {e : Effect} {t : Transfer} (fired : Body.issue r m pc a = some e) (data : e.data = some t) :
    ∃ p, a = .mem p ∧ SailMemory.issue r m pc p = some e := by
  cases a with
  | mem p => exact ⟨_,rfl,fired⟩
  | branch p =>
    cases p <;> simp only [Body.issue,SailControl.effect,Option.pure_def] at fired
    all_goals first | (cases fired; contradiction)
                    | (obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp fired; cases ret; contradiction)
  | add p => cases fired; contradiction
  | simd p => cases fired; contradiction
  | scalar p =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp fired
    contradiction

theorem exactCalls {req : Call} {s : State} {a : Body.Action} {tree : Effects.Tree} {e : Effect}
    (plan : Body.action s.pc req = some a) (hit : Effects.lookup req = some tree)
    (fired : Body.issue (inflate s.regs) s.bytes s.pc a = some e) :
    Exact req s e := by
  intro t data
  obtain ⟨p,rfl,step⟩ := shape fired data
  obtain ⟨off,offset,sup,unique,found⟩ := bound plan hit
  refine ⟨p,paths p off,plan,found,UXTX.reached plan hit,both _ _ _ _,?_⟩
  intro c lse
  rw [side]
  obtain ⟨x,z,eq,run,calls,writes,ds,base,pc,next⟩ := committed c lse sup offset step
  have same : x = t := Option.some.inj (eq.symm.trans data)
  subst x
  have outer : applyTrace s z = Flat.commit s e := by
    rw [applyTrace,Flat.commit,data,← writes,Trace.writes,ds,base,pc,next,writeOrder _ _ _ _ unique]
  refine ⟨z,run,calls,writes,outer,?_⟩
  intro dev
  let env : Parts.Env := ⟨c,lse,dev⟩
  have valid : ∀ u ∈ ((choices c p off).pick lse false).routes, Parts.Valid u.bytes u.joint := by
    rw [pick]; exact Parts.validPlan _ _ _ _ sup
  obtain ⟨drove,sound⟩ := Parts.drove env _ _ valid run
  obtain ⟨y,ey,flow,_⟩ := issued offset step
  have eqt := Option.some.inj (ey.symm.trans data)
  subst y
  refine ⟨drove,?_,flow.nowrap,?_⟩
  · rw [← outer,applySingles,applyTrace,Parts.installEq _ s.bytes _ sound]
  intro q member
  have ok := sound q member
  rw [calls] at member
  obtain ⟨st,lo,hi⟩ := packetRange p lse t flow.size q member
  refine ⟨ok,lo,hi,Parts.scheduleAt _ _ _ _,?_⟩
  intro x seen
  obtain ⟨a,b,d,reply⟩ := (Parts.details env _ _ ok).2 x seen
  exact ⟨Nat.le_trans lo a,b,Nat.le_trans d hi,fun h => reply (st.symm.trans h)⟩

theorem sites {s : State} {w : Nat} {e : Effect} (site : (s.pc,w) ∈ HiddenRegisters.sites)
    (ok : RetailDecode.execute (inflate s.regs) s.bytes s.pc w = some e) :
    ∃ req, (∀ o, Body.request o w = some req) ∧ Exact req s e := by
  obtain ⟨req,a,asked,act,_⟩ := Body.agreement site
  obtain ⟨tree,found,_⟩ := Effects.reached site (asked .sail)
  rw [← Body.faithful site .sail] at ok
  simp only [Body.dispatch,asked,act,Body.verifiedEq,bind,Option.bind_some] at ok
  exact ⟨req,asked,exactCalls act found ok⟩

#print axioms destinationOrder
#print axioms exactCalls
#print axioms sites
end NiuePay.MemoryCalls
