import HostFlowDynamicExecution
import HostMixedReceiptByLabel

/-! An ordinary proof may supply these execution and local obligations
    even where the separate static host pass refuses a body. A uniform
    time bound follows by replaying a successful smaller step budget at
    unchanged depth. No structural call-depth scan is required. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Raw.Full.Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program} {slots : List Nat} {i n : Nat}
    {args : List Full.Value} {input : Calls.Oracle} {w : Effects.World}
    {obs : Machine.Obs} {b small : Raw.Budget} {limit : Bool}

theorem largerClock (steps : small.steps ≤ b.steps) (depth : small.depth = b.depth)
    (same : limit = true → small = b)
    (ok : satisfies p i args input obs w small n limit (Machine.VC.Finite.promise args w)) :
    satisfies p i args input obs w b n limit (promises args) := by
  have generated := (functionIff.mpr ok).2
  obtain ⟨pos,f,c,s,idx,start,prep,_⟩ := ok
  refine functionIff.mp ⟨by omega,?_⟩
  simp only [Machine.VC.initial,idx,start,prep,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def] at generated ⊢
  apply equivalent.mpr
  intro tape
  have run := equivalent.mp generated tape
  have eq : Calls.boot f i s small input = Calls.boot f i s b input := by
    simp only [Calls.boot,depth]
  rw [eq] at run
  have equal : drive machine (Machine.engine obs) p f small n c ⟨Calls.boot f i s b input,w,tape⟩ =
      drive machine (Machine.engine obs) p f b n c ⟨Calls.boot f i s b input,w,tape⟩ := by
    rcases StepBudget.compare (cur := machine) (eng := Machine.engine obs) (p := p) (f := f)
      (n := n) (c := c) (s := ⟨Calls.boot f i s b input,w,tape⟩) steps depth with yes | ⟨site,ticks,no⟩
    · exact yes
    rw [no] at run
    rw [same run.2]
  rw [equal] at run
  cases result : drive machine (Machine.engine obs) p f b n c ⟨Calls.boot f i s b input,w,tape⟩ with
  | success out =>
    rw [result] at run
    exact run.2
  | rejected =>
    rw [result] at run
    exact run

theorem ordinaryExecution (decl : Machine.VC.NoHostBodies p = true)
    (ok : Raw.Full.Goal.Package.Correct p) : Execution slots p := by
  have settled := Machine.VC.Finite.sound (Machine.VC.Finite.generated decl ok)
  intro i _ f code idx body args good pre input
  obtain ⟨safe,total⟩ := settled i f code idx body args good pre
  refine ⟨fun obs w b positive n =>
    largerClock (Nat.le_refl _) rfl (fun _ => rfl) (safe input obs w b positive n),?_⟩
  intro must
  obtain ⟨depth,steps,done⟩ := total must input
  let time := max depth (10*steps+4)
  refine ⟨time,?_⟩
  intro b room high obs w n enough
  unfold time at room high enough
  let small : Raw.Budget := ⟨steps,b.depth⟩
  have result := done small (by dsimp [small]; omega) (by dsimp [small]; omega)
    (Nat.le_refl _) n (by
      simp [Raw.rank,Raw.charge,Raw.bill,Raw.cost,Raw.start,small]
      omega) obs w
  exact largerClock (small := small) (by dsimp [small]; omega) rfl (by simp) result

open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage Coverage.Transcript
open ServiceRows ServiceRows.Discharged
open Binding Binding.QuestionText
open Ukehi NativeProof EvidenceReplay
variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {t : Packet} {ls : List Ukehi.Line}

omit [Meaning] in
theorem ordinarySource [m : Meaning] (ok : Receipts.ByLabel.inspect bs observer = some (d,p,t,ls))
    (eqs : Raw.Full.Goal.Follows p m) (answers : Binding.Answers p d.inventory ls) :
    Execution slots p ∧ Uniform slots p := by
  have pass := (Receipts.ByLabel.inspected.mp ok).2.2
  have valid := (Receipts.ByLabel.source ok eqs answers).1
  have run : Execution slots p := ordinaryExecution (Receipts.Regular.ready pass).1.noHost valid
  exact ⟨run,extract run⟩

omit [Meaning] in
theorem ordinaryReceipts (ok : Receipts.Regular.verify bs observer profile base rows = some (d,p,t,ls)) :
    ∀ m, Raw.Full.Goal.Follows p m → @Execution m slots p ∧ @Uniform m slots p := by
  obtain ⟨read,answers⟩ := Receipts.ByLabel.replayed ok
  intro m eqs
  letI : Meaning := m
  exact ordinarySource read eqs (answers m eqs)

#print axioms largerClock
#print axioms ordinaryExecution
#print axioms ordinarySource
#print axioms ordinaryReceipts
end Makoto.S1.HostLive.StaticFlow.Dynamic
