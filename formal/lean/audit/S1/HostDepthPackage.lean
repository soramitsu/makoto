import HostDepthScalar
import HostHeapContracts
import GateBundle

/-! Discharge the mixed package rule one decoded body at a time. -/
namespace Makoto.S1.HostReserve.VC.Package.Depth
open Schema Raw.Full HostLive HostBox Raw.Full.Goal
open HostLive.Machine.VC.Depth
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {a : Input} {obs : Obs}
  {limit : Bool} {next : Nat} {i : Nat} {f : Func} {code : Raw.Block}
  {args : List Raw.Full.Value} {input : Calls.Oracle} {w : Effects.World}
  {b : Raw.Budget} {n : Nat}

theorem transport (ok : Bridge.declarations p = true)
    (proof : Machine.VC.conditions p a.fid a.args a.input obs a.world a.budget
      (Bound.threshold a.budget) limit (Machine.VC.Depth.promises a.args)) :
    goals p a obs limit (Package.promises a.args) := by
  apply functionIff.mpr
  have kept := Bridge.extendEntry (a := Bound.atFuel a (Bound.threshold a.budget))
    (obs := obs) (post := Machine.VC.Depth.promises a.args) ok proof
  apply weaken _ (functionIff.mp kept)
  rintro g c z v ⟨_,_,post,_,_⟩
  exact post

def row (p : Schema.Program) (next i : Nat) (f : Func) (args : List Raw.Full.Value)
    (input : Calls.Oracle) :=
  (∀ (b : Raw.Budget), 0 < b.depth → ∀ obs w,
    goals p ⟨i,args,b,0,next,w,input⟩ obs true (Package.promises args)) ∧
  (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
    0 < b.depth → depth ≤ b.depth → steps ≤ b.steps → ∀ obs w,
    goals p ⟨i,args,b,0,next,w,input⟩ obs false (Package.promises args))

theorem scalarRow (decl : Bridge.declarations p = true)
    (no : quiet p = true) (hosts : Machine.VC.NoHostBodies p = true)
    (idx : p.fns[i]? = some f) (body : f.body = some code)
    (scan : Raw.Ceiling.scan p 64 0 code = true)
    (checked : ScalarReplay.Settled p i f code)
    (good : Static.Admissible p f args) (pre : Requires p f args) : row p next i f args input := by
  obtain ⟨safe,steps,returns⟩ := checked.2 args good pre
  constructor
  · intro b pos obs w
    apply transport decl
    apply scalar no hosts idx body scan pos
    have h := safe b (Bound.threshold b)
    cases run : Raw.Full.enter p i args b (Bound.threshold b) with
    | success => rw [run] at h; exact h
    | rejected => rw [run] at h; exact ⟨h,rfl⟩
  · intro _
    refine ⟨1,steps,fun b pos _ time obs w => ?_⟩
    apply transport decl
    apply scalar no hosts idx body scan pos
    obtain ⟨out,ran,post⟩ := returns b pos time (Bound.threshold b) (by
      simp [Raw.rank,Raw.charge,Raw.bill,Raw.cost,Raw.start,Bound.threshold]
      <;> omega)
    rw [ran]
    exact post

def reference (p : Schema.Program) (i : Nat) (f : Func) (c : Raw.Config Raw.Window)
    (m : Store) (depth : Nat) :=
  ∀ obs steps n w, Machine.VC.all Raw.machine p f obs ⟨steps,depth⟩ true
    (Machine.VC.Depth.promises [] p f) n c (Calls.boot f i m ⟨steps,depth⟩) w

theorem hostRow {m : Store} {depth : Nat} {c : Raw.Config Raw.Window}
    (decl : Bridge.declarations p = true) (no : quiet p = true)
    (hosts : Machine.VC.NoHostBodies p = true) (idx : p.fns[i]? = some f)
    (body : f.body = some code) (scan : Raw.Ceiling.scan p 64 (depth-1) code = true)
    (positive : 0 < depth) (start : Raw.beginAt Raw.machine p i = some c)
    (ready : Calls.prepare p f [] = some m) (params : f.params = []) (div : f.mayDiverge = true)
    (ref : reference p i f c m depth) (good : Static.Admissible p f args) :
    row p next i f args input := by
  have empty : args = [] := by simpa [params] using good.count
  subst args
  constructor
  · intro b pos obs w
    apply transport decl
    have init : Machine.VC.initial p i [] = some (f,c,m) := by simp [Machine.VC.initial,idx,start,ready]
    refine ⟨pos,?_⟩
    rw [init]
    let fromB : Raw.Budget := ⟨b.steps,depth⟩
    have cap := Raw.Ceiling.initial (b := fromB) positive idx body scan start
    exact transfer (b := fromB) (b' := b) (s := Calls.boot f i m fromB)
      (t := Calls.boot f i m b input) no hosts rfl
      respectsPromises cap (.inl rfl) (Calls.bootSynced positive start)
      (Calls.bootSynced pos start) ⟨rfl,rfl⟩
      (Machine.VC.equivalent.mpr (ref obs b.steps (Bound.threshold b) w))
  · intro closed; rw [div] at closed; contradiction

#print axioms scalarRow
#print axioms hostRow
end Makoto.S1.HostReserve.VC.Package.Depth
