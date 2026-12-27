import HostHeapDepthEntry

/-! A total function needs one successful pair of budgets per input.
    For a function permitted to diverge a cofinal family of safety
    checks suffices. The choices of bounds precede the quantifiers
    over worlds and observations, as in the original package goals. -/
namespace Makoto.S1.HostReserve.VC.Depth
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Schema.Program} {a : Input} {obs : Obs} {post : Contract} {next : Nat}

/-- Increasing both coordinates to a common bound suffices for safety. -/
theorem diagonal (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (stable : ∀ f, respects (post p f)) (pos : 0 < a.budget.depth)
    (ok : ∀ m, 0 < m → Package.goals p {a with budget := ⟨m,m⟩} obs true post) :
    Package.goals p a obs true post := by
  let m := max a.budget.steps a.budget.depth
  let t := {a with budget := ⟨m,m⟩}
  have depth : a.budget.depth ≤ m := Nat.le_max_right _ _
  have safe : Bound.verified p (Bound.atSteps t a.budget.steps) obs true post :=
    Bound.below (a := t) (limit := true) (Nat.le_max_left _ _) (ok m (Nat.lt_of_lt_of_le pos depth))
  exact (entry (a := Bound.atFuel a (Bound.threshold a.budget)) (obs := obs)
    decl hosts (observed stable) pos depth).2 (Bound.exactCheck.mpr safe)

variable [Raw.Full.Goal.Meaning]

def rows (p : Schema.Program) (next : Nat) : Prop :=
  ∀ i (f : Func) (code : Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Raw.Full.Goal.Requires p f args → ∀ input,
      if f.mayDiverge then
        ∀ m, 0 < m → ∀ obs w,
          Package.goals p ⟨i,args,⟨m,m⟩,0,next,w,input⟩ obs true (Package.promises args)
      else
        ∃ b : Budget, 0 < b.depth ∧ ∀ obs w,
          Package.goals p ⟨i,args,b,0,next,w,input⟩ obs false (Package.promises args)

theorem necessary (ok : Package.AllGoals p next) : rows p next := by
  intro i f code idx body args admissible pre input
  obtain ⟨safe,done⟩ := ok i f code idx body args admissible pre input
  split
  · exact fun m pos => safe ⟨m,m⟩ pos
  · rename_i total
    obtain ⟨d,t,run⟩ := done (Bool.eq_false_iff.mpr total)
    exact ⟨⟨t,d+1⟩,Nat.succ_pos d,run ⟨t,d+1⟩ (Nat.succ_pos d) (Nat.le_succ d) (Nat.le_refl _)⟩

theorem sufficient (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (ok : rows p next) : Package.AllGoals p next := by
  intro i f code idx body args admissible pre input
  have row := ok i f code idx body args admissible pre input
  split at row
  · rename_i diverges
    refine ⟨?_,fun h => by rw [h] at diverges; contradiction⟩
    intro b pos obs w
    exact diagonal decl hosts (promises args) pos (fun m positive => row m positive obs w)
  · obtain ⟨cost,_,run⟩ := row
    constructor
    · intro b pos obs w
      exact Bound.exactCheck.mpr (rectangle decl hosts (promises args) (run obs w) b pos).1
    · exact fun _ => ⟨cost.depth,cost.steps,fun b pos depth time obs w =>
        Bound.exactCheck.mpr ((rectangle decl hosts (promises args) (run obs w) b pos).2 depth time)⟩

theorem equivalent (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true) :
    rows p next ↔ Package.Correct p next :=
  (Iff.intro (sufficient decl hosts) necessary).trans Package.equivalent

theorem fromBytes {bs : List UInt8} (read : Raw.decodeAll bs = some p)
    (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (ok : ∀ n, rows p n) : (∀ q, Raw.Represents bs q ↔ q = p) ∧
      ∀ n, Package.AllGoals p n ∧ Package.Correct p n :=
  ⟨Raw.uniqueAt read,fun n => ⟨sufficient decl hosts (ok n),(equivalent decl hosts).mp (ok n)⟩⟩

end Makoto.S1.HostReserve.VC.Depth
