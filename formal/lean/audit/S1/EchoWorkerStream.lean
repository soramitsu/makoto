import EchoParentRoute
import EchoWorkerMixed

/-! Extract an ordered list of the worker stores which reach site 47.
    Each record carries its worker identity through a merge. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Capture
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {d : Turn.Code} {s t : Store} {m : Calls.State}
    {fd parent : Int} {b : Budget} {base : Meaning} {fuel n u : Nat} {obs : Machine.Obs}
    {w z : IOState obs} {xs : List Int} {rs : List Record}

structure Event where
  task : Nat
  store : Store
  record : Record

def Valid (e : Event) := Posting.Counts e.store e.record

inductive Stream (p : Schema.Program) (d : Turn.Code) (m : Calls.State) (fd parent : Int)
    (base : Meaning) (b : Budget) (fuel task : Nat) {obs : Machine.Obs} :
    Nat → Store → IOState obs → List Int → Nat → List Event → Store → IOState obs → Prop where
  | done {n s w xs u t z : _} :
      Turn.Route p d m fd parent base b fuel n s w xs u [] t z →
      Stream p d m fd parent base b fuel task n s w xs u [] t z
  | stop {n s w xs u t mid : _} {out : EchoBuffer.Result (IOState obs)} :
      Turn.Cycle d p m fd parent base b fuel s n w xs u out t mid → out.stop = true →
      Stream p d m fd parent base b fuel task n s w xs u [⟨task,mid,record w fd xs u out⟩] mid out.world
  | more {n s w xs u t mid es last z : _} {out : EchoBuffer.Result (IOState obs)} :
      Turn.Cycle d p m fd parent base b fuel s n w xs u out t mid → out.stop = false →
      Stream p d m fd parent base b fuel task (n+1) mid out.world out.buffer out.used es last z →
      Stream p d m fd parent base b fuel task n s w xs u (⟨task,mid,record w fd xs u out⟩::es) last z

theorem extract (task : Nat) (run : Turn.Route p d m fd parent base b fuel n s w xs u rs t z) :
    ∃ es, Stream p d m fd parent base b fuel task n s w xs u es t z ∧
      es.map Event.record = rs ∧ ∀ e ∈ es, Valid e ∧ e.task = task := by
  induction run with
  | limit h => exact ⟨[],.done (.limit h),rfl,by simp⟩
  | full a h l => exact ⟨[],.done (.full a h l),rfl,by simp⟩
  | closed a h r l => exact ⟨[],.done (.closed a h r l),rfl,by simp⟩
  | stop _ _ cycle stop _ =>
    refine ⟨_,.stop cycle stop,rfl,?_⟩
    exact List.forall_mem_cons.mpr ⟨⟨cycle.counts,rfl⟩,by simp⟩
  | more _ _ cycle again _ _ ih =>
    obtain ⟨es,stream,eq,all⟩ := ih
    exact ⟨_,.more cycle again stream,by simp [eq],List.forall_mem_cons.mpr ⟨⟨cycle.counts,rfl⟩,all⟩⟩

inductive Merge : List Event → List Event → List Event → Prop where
  | done : Merge [] [] []
  | left {e a b c : _} : Merge a b c → Merge (e::a) b (e::c)
  | right {e a b c : _} : Merge a b c → Merge a (e::b) (e::c)

structure Ordered (p : Schema.Program) (es : List Event) : Prop where
  order : Scheduled p (es.map Event.record)
  counts : ∀ e ∈ es, Valid e

theorem ordered (task : Nat) (run : Turn.Route p d m fd parent base b fuel 0 s w initial 0 rs t z)
    (net : Network p fd m.input (Writes p d.sender fd base obs m.input b fuel) 1000000 w initial 0 rs z) :
    ∃ es, Stream p d m fd parent base b fuel task 0 s w initial 0 es t z ∧
      es.map Event.record = rs ∧ Ordered p es := by
  obtain ⟨es,stream,eq,valid⟩ := extract task run
  exact ⟨es,stream,eq,⟨by rw [eq]; exact .service net,fun e mem => (valid e mem).1⟩⟩

variable {a b c : List Event}

theorem Merge.order (h : Merge a b c) :
    Interleaves (a.map Event.record) (b.map Event.record) (c.map Event.record) := by
  induction h with
  | done => exact .empty
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Merge.included (h : Merge a b c) : ∀ e ∈ c, e ∈ a ∨ e ∈ b := by
  induction h <;> simp_all <;> grind

theorem Merge.ordered (h : Merge a b c) (l : Ordered p a) (r : Ordered p b) : Ordered p c := by
  refine ⟨.merge l.order r.order h.order,?_⟩
  intro e mem
  exact (h.included e mem).elim (l.counts e) (r.counts e)

#print axioms ordered
#print axioms Merge.ordered
end Makoto.S1.HostLive.StaticFlow.Worker.Capture
