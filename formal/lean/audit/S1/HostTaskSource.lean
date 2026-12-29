import HostTaskCount
import HostHeapDepthPackage
import HostHeapKeepPackage

/-! Lift any two activated package entries to the fork and join driver.
    They have independent inputs, worlds and allocation stocks. Each
    completed answer satisfies the original function's postcondition. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Pair.Source
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {obs : Obs}
  {f g : Func} {a b : Input} {limit : Bool}

def accepts (p : Schema.Program) (f : Func) (a : Input) (limit : Bool) : Answer → Prop
  | .limit => limit = true
  | .returned _ s v => Raw.Full.Goal.Promises p f a.args s.calls.live.store v ∧
      s.stock = [] ∧ a.next ≤ s.next ∧ (v.owners ++ Calls.engine.books s.calls).Nodup

theorem certify (idx : p.fns[a.fid]? = some f)
    (run : satisfies p a obs limit (Bound.visiblePost (Package.promises a.args))) :
    certified p obs a (accepts p f a limit) := by
  refine ⟨limit,id,functionIff.mpr ?_⟩
  obtain ⟨depth,h,c,m,found,start,prep,all⟩ := run
  rw [idx] at found
  cases found
  refine ⟨depth,f,c,m,idx,start,prep,fun oracle rs => ?_⟩
  specialize all oracle rs
  dsimp only at all ⊢
  cases result : HostReserve.enter p (actual a oracle rs) with
  | rejected => rw [result] at all; exact all
  | success out =>
    rw [result] at all
    exact ⟨all.1,⟨all.2.1,rfl,all.2.2.1,all.2.2.2.1⟩,all.2.2⟩

theorem safe (ok : Package.AllGoals p a.next) (entry : Entry p f a)
    (pos : 0 < a.budget.depth) : certified p obs a (accepts p f a true) := by
  obtain ⟨code,body⟩ := entry.body
  have valid := (Package.equivalent.mp ok a.fid f code entry.idx body a.args entry.args entry.pre
    a.input).1 a.budget pos obs a.world
  exact certify entry.idx (valid.1 a.fuel)

def funded (a : Input) (b : Budget) (n : Nat) := {a with budget := b, fuel := n}

theorem total (ok : Package.AllGoals p a.next) (entry : Entry p f a)
    (finite : f.mayDiverge = false) :
    ∃ d t, ∀ (z : Budget), 0 < z.depth → d ≤ z.depth → t ≤ z.steps →
      ∀ n, Bound.threshold z ≤ n → ∀ o,
        certified p o (funded a z n) (accepts p f (funded a z n) false) := by
  obtain ⟨code,body⟩ := entry.body
  obtain ⟨d,t,run⟩ := (Package.equivalent.mp ok a.fid f code entry.idx body a.args
    entry.args entry.pre a.input).2 finite
  exact ⟨d,t,fun z pos deep time n high o =>
    certify entry.idx ((run z pos deep time o a.world).2 rfl n high)⟩

/-- A bound at the selected world suffices here. Other entries need
    neither certificates nor any bounds. -/
theorem single (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (idx : p.fns[a.fid]? = some f) (ok : Package.goals p a obs false (Package.promises a.args))
    {z : Budget} {n : Nat} (pos : 0 < z.depth)
    (paid : limit = false → a.budget.depth ≤ z.depth ∧ a.budget.steps ≤ z.steps ∧ Bound.threshold z ≤ n) :
    certified p obs (funded a z n) (accepts p f (funded a z n) limit) := by
  have run := Depth.rectangle decl hosts (Depth.promises a.args) ok z pos
  apply certify (a := funded a z n) idx
  cases limit with
  | true => exact run.1.1 n
  | false =>
    obtain ⟨depth,time,fuel⟩ := paid rfl
    exact (run.2 depth time).2 rfl n fuel

variable [DecidableEq (Payload obs)]

def Bounded (p : Schema.Program) (obs : Obs) [DecidableEq (Payload obs)]
    (a b : Input) (left right : Answer → Prop) :=
  let driver' := driver a b obs
  let spec' := invariant left right obs
  Correct p driver' spec' 0 .fork ∧
    Tasks.Bound.finishes (machine p driver') (spec'.result 0) (ceiling a b)
      (Tasks.initial 0 (.task .fork)) ∧
    ∃ x y, Tasks.Reachable (machine p driver') (Tasks.initial 0 (.task .fork)) (.exit (.done x y)) ∧
      left x ∧ ∀ v, y = some v → right v

omit [Raw.Full.Goal.Meaning] in
theorem bounded {left right : Answer → Prop} (l : certified p obs a left) (r : certified p obs b right) :
    Bounded p obs a b left right :=
  ⟨sound l r,complete l r,existsExit l r⟩

theorem scheduled (ok : ∀ next, Package.AllGoals p next)
    (left : Entry p f a) (right : Entry p g b)
    (first : 0 < a.budget.depth) (second : 0 < b.budget.depth) :
    Bounded p obs a b (accepts p f a true) (accepts p g b true) :=
  bounded (safe (ok _) left first) (safe (ok _) right second)

theorem fromBytes {bs : List UInt8} (ok : StaticBox.Keep.verify bs = some p)
    (left : Entry p f a) (right : Entry p g b)
    (first : 0 < a.budget.depth) (second : 0 < b.budget.depth) :
    (∀ q, Represents bs q ↔ q = p) ∧ Bounded p obs a b (accepts p f a true) (accepts p g b true) := by
  obtain ⟨unique,all⟩ := StaticBox.Keep.fromBytes ok
  exact ⟨unique,scheduled (fun n => (all n).1) left right first second⟩

end Makoto.S1.HostReserve.VC.Scheduled.Pair.Source
