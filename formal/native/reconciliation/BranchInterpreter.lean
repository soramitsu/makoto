import BranchCode

/-! Give the interpreted branch programs concrete effects on the projected
machine. The entry performs the normal reset continuation. The enabled
record and sample calls use the disabled-recording summaries. There is
no effect of an inactive sample on an untaken branch. -/
namespace NiuePay.BranchInterpreter
open BranchHelper Trajectory BranchProgram
open Trajectory.Dispatch (Origin)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def tag : Kind → Nat
  | .direct => 128
  | .call => 129
  | .ret => 130
  | .reset => 133
  | .unknown => 134

def code : Request → Option Nat
  | .fall => none
  | .branch _ k => some (tag k)

def target : Request → Nat
  | .fall => 0
  | .branch x _ => x

structure Frame where
  state : State
  mapped : Option Nat
  output : Option Nat

def applyAction (m : Model) (cfg : Config) (q : Request) (f : Frame) :
    Action → Option Frame
  | .hint k => do
    let .branch _ kind := q | none
    if tag kind != k then none else
      some { f with state := { f.state with kind := if m.hint then kind else f.state.kind } }
  | .mapTarget => do
    let a ← address m cfg (target q)
    return { f with mapped := some a }
  | .record _ => some { f with state := { f.state with lastValid := false } }
  | .sample _ true => some { f with state := { f.state with previousValid := false } }
  | .sample _ false => some f
  | .announce => do
    let a ← f.mapped
    return { f with output := some a }
  | .setPC => do
    let a ← f.mapped
    return { f with state := { f.state with pc := a } }
  | .setTaken => some { f with state := { f.state with taken := true } }

def interpret (p : Programs) (m : Model) (cfg : Config) (s : State) (q : Request) :
    Option Result := do
  let trace ← execute p (code q)
  let init := { s with kind := enter m s.kind, taken := false }
  let f ← trace.foldlM (applyAction m cfg q) ⟨init,none,none⟩
  let next := if f.state.taken then f.state else { f.state with pc := (f.state.pc+4)%2^64 }
  return ⟨next,f.output⟩

variable {p : Programs} {m : Model}

/-- Includes reset and arbitrary addresses, with either choice of both
revision-sensitive writes. There is no BranchTo UNKNOWN in this fragment. -/
theorem agree (ok : covers p = true) (valid : Valid m)
    (cfg : Config) (s : State) (q : Request) (allowed : code q ≠ some 134) :
    interpret p m cfg s q = step m cfg s q := by
  have known : code q ∈ [none,some 128,some 129,some 130,some 131,some 132,some 133] := by
    cases q with
    | fall => decide
    | branch x k => cases k <;> simp [code,tag] at allowed ⊢
  unfold interpret
  rw [accepted ok _ known]
  cases q with
  | fall => rfl
  | branch x k =>
    cases k <;> simp [BranchHelper.step,code,tag,expected,applyAction,target,
      computed valid,List.foldlM] at allowed ⊢

def resolve (p : Programs) (m : Model) (h : State) (ev : Option Effects.Event) :=
  (request ev).bind (interpret p m profile64 h)

theorem resolution (ok : covers p = true) (valid : Valid m)
    (h : State) (ev : Option Effects.Event) :
    resolve p m h ev = (request ev).bind (step m profile64 h) := by
  unfold resolve request
  split <;> first | rfl | exact agree ok valid _ _ _ (by simp [code,tag])

def issue (p : Programs) (m : Model) (a : Origin) (lse dev : Flat.State → Bool)
    (s : Flat.State) (h : State) : Option (Flat.State × State × Option Nat) := do
  let w ← Flat.fetch s.bytes s.pc
  if SailControl.isBranch w then
    let es ← BranchOperands.live a s w
    let e ← BranchCalls.retire s.pc es
    let v ← resolve p m h es.getLast?
    return ({ Flat.commit s e with pc := v.state.pc },v.state,v.announced)
  else
    BranchHelper.issue m a lse dev s h

theorem issueEq (ok : covers p = true) (valid : Valid m)
    (a : Origin) (lse dev : Flat.State → Bool) (s : Flat.State) (h : State) :
    issue p m a lse dev s h = BranchOperands.issue m a lse dev s h := by
  simp only [issue,BranchOperands.issue,resolution ok valid,bind,Option.bind_assoc]

def drive (p : Programs) (m : Model) (a : Origin) (lse dev : Flat.State → Bool) :
    Nat → Flat.State → State → Option (Flat.State × State × List (Option Nat))
  | 0, s, h => some (s,h,[])
  | n+1, s, h => do
    let (t,v,e) ← issue p m a lse dev s h
    let (u,z,es) ← drive p m a lse dev n t v
    return (u,z,e::es)

theorem simulation (ok : covers p = true) (valid : Valid m)
    (a : Origin) (lse dev : Flat.State → Bool) (n : Nat) :
    drive p m a lse dev n = BranchOperands.drive m a lse dev n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s h
    simp only [drive,BranchOperands.drive,issueEq ok valid,ih]

#print axioms agree
#print axioms resolution
#print axioms issueEq
#print axioms simulation
end NiuePay.BranchInterpreter
