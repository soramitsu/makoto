import TrajectoryJoin
import SailPiece00

/-! One state at every interface, including all 32 Q registers, flags,
the entire stack and 96 publication bytes. The PC selects the memory
permissions. The step index limits writes to the publication window.
The interpreter takes no trace, branch choices or call schedule. -/
namespace NiuePay.Trajectory
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

abbrev Machine := Frame × Nat
abbrev Next := Nat → Machine → Option Machine

def view (s : SailEntry.State) : Machine := (⟨s.pc,flatten s.regs,s.stack,true⟩,s.output)
def start := view SailPiece00.initial
def point (f : Frame) : Machine := (f,start.2)

def outside : Next := fun i s => do
  guard (callee s.1.pc = false)
  let (t,_) ← SailEntry.compute SailPiece00.pointer SailPiece00.header
    ⟨s.1.pc,inflate s.1.regs,s.1.stack,s.2,i,0,0⟩
  return view t

def cpu (img : Image) : Next := fun i s =>
  if callee s.1.pc then
    (step imageCode img (beginBlock s.1)).map fun t => (endBlock t,s.2)
  else outside i s

/-- Execute n steps from index i, failing at the first unsupported step. -/
def run (f : Next) : Nat → Nat → Machine → Option Machine :=
  Nat.rec (fun _ => some) (fun _ rest i s => (f i s).bind (rest (i+1)))

variable {img : Image} {n m i : Nat} {x y z : Machine}

theorem continueRun {f : Next} (first : run f n i x = some y)
    (last : run f m (i+n) y = some z) : run f (n+m) i x = some z := by
  induction n generalizing x i with
  | zero =>
    rw [Nat.zero_add]
    change some x = some y at first
    cases first
    exact last
  | succ n ih =>
    rw [Nat.succ_add]
    change (f i x).bind (run f n (i+1)) = some y at first
    change (f i x).bind (run f (n+m) (i+1)) = some z
    cases next : f i x with
    | none => simp [next] at first
    | some t =>
      rw [next] at first
      rw [show i+n.succ = i+1+n by omega] at last
      exact ih (x := t) first last

theorem fromCaller (img : Image) (ok : run outside n i x = some y) :
    run (cpu img) n i x = some y := by
  induction n generalizing x i with
  | zero => exact ok
  | succ n ih =>
    change (outside i x).bind (run outside n (i+1)) = some y at ok
    have h : callee x.1.pc = false := by
      apply Classical.byContradiction
      intro wrong
      simp [outside,guard,wrong,failure] at ok
    change (cpu img i x).bind (run (cpu img) n (i+1)) = some y
    rw [show cpu img i x = outside i x by simp [cpu,h]]
    cases e : outside i x with
    | none => simp [e] at ok
    | some t =>
      rw [e] at ok
      exact ih (i := i+1) (x := t) ok

private theorem inside {s t : Work} (ok : step imageCode img s = some t) :
    callee s.pc = true := by
  apply Classical.byContradiction
  intro h
  simp [step,imageCode,h] at ok

theorem fromSteps {s t : Work} (small : Fits s) (ok : steps imageCode img n s = some t)
    (out i : Nat) : run (cpu img) n i (endBlock s,out) = some (endBlock t,out) := by
  induction n generalizing s i with
  | zero =>
    change some s = some t at ok
    cases ok
    rfl
  | succ n ih =>
    change (step imageCode img s).bind (steps imageCode img n) = some t at ok
    obtain ⟨u,first,last⟩ := Option.bind_eq_some_iff.mp ok
    have here : cpu img i (endBlock s,out) = some (endBlock u,out) := by
      simp only [cpu,show callee (endBlock s).pc = true from inside first,
        if_true,restore small,first,Option.map_some]
    change (cpu img i (endBlock s,out)).bind (run (cpu img) n (i+1)) = _
    rw [here]
    exact ih (fits_step first) last (i+1)

theorem fromVector {s t : Frame} (i : Nat) (ok : Runs imageCode img n s t) :
    run (cpu img) n i (point s) = some (point t) :=
  fromSteps (fits s) ok.exactRun start.2 i

#print axioms continueRun
#print axioms fromCaller
#print axioms fromSteps
#print axioms fromVector
end NiuePay.Trajectory
