import HostMixedListenerOffset

/-! Choose one driver before the tape or the allocation oracle is
    observed. Replay each matching listener input at cursor zero and
    leave every unmatched active request explicit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


open Entry.Transcript (Report listen agrees turns)
variable {fd : Int} {r : Report emptyObs} {rs : Machine.Tape emptyObs}
    {base : Drivers} {i : Nat}

def relative (base : Drivers) : Drivers := fun obs a =>
  shift a.next (base obs {a with next := 0})

theorem applied (base : Drivers) (x : HostReserve.VC.Input) :
    relative base emptyObs x = shift x.next (base emptyObs {x with next := 0}) := rfl

def Successful (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n i, turns fd ≤ n → Entry.Transcript.allowance fd ≤ i → ∀ o,
      let req := actual (input 0 n i) o rs
      Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req)

def Unmatched (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ a, Awake a → ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
    let req := actual a o tape
    Runtime p req (drivers obs a) (Dispatch.read bs req)

def All (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ a, Awake a → ∀ obs tape o,
    let req := actual a o tape
    Runtime p req (drivers obs a) (Dispatch.read bs req)

theorem success (all : All bs p (relative base)) :
    Successful bs p base := by
  intro fd r read tape same yes n i fuel room o
  have awake : Awake (input 0 n i) := by
    refine ⟨rfl,rfl,show 1 < (3 : Nat) by decide,?_,?_⟩
    · change 1 < i
      simp [Entry.Transcript.allowance,Int.not_lt.mpr yes] at room
      omega
    · change 1 < n
      simp [turns,Int.not_lt.mpr yes] at fuel
      omega
  have clean := (runtime read same 0 n i o (base emptyObs (input 0 n i))).mp
    (all _ awake emptyObs tape o)
  have oracle : (fun j => o (0+j)) = o := by funext j; simp
  change Runtime p (actual (input 0 n i) (fun j => o (0+j)) tape) _
    (Dispatch.read bs (actual (input 0 n i) (fun j => o (0+j)) tape)) at clean
  rw [oracle] at clean
  exact clean

theorem partition :
    All bs p (relative base) ↔ Successful bs p base ∧ Unmatched bs p (relative base) := by
  constructor
  · exact fun all => ⟨success all,fun x h obs rs _ => all x h obs rs⟩
  rintro ⟨zero,rest⟩ x active obs tape o
  by_cases seen : Recorded bs p obs x tape
  · cases seen with
    | @matchTape fd r tape k n i read same =>
      by_cases early : fd < 0 ∨ n < turns fd ∨ i < Entry.Transcript.allowance fd
      · exact returned (.captured k n i read same early) o _
      exact (runtime read same k n i o (base emptyObs (input 0 n i))).mpr
        (zero fd r read tape same (by omega) n i (by omega) (by omega) (fun j => o (k+j)))
  exact rest x active obs tape seen o

theorem certificate (ok : echo bs = some p) (ready : check p = true) (base : Drivers) :
    Certified bs p (relative base) ↔ Successful bs p base ∧ Unmatched bs p (relative base) := by
  rw [← partition]
  obtain ⟨dec,_,entry⟩ := Transcript.checked ok
  constructor
  · intro cert a active obs rs o
    obtain ⟨m,eqs⟩ := cert.2.1
    cases slot : p.fns[10]? with
    | none => simp [entryShape,slot] at entry
    | some f =>
      obtain ⟨_,_,_,out,_⟩ := shape entry slot
      exact (dispatch (M := m) dec ready slot out active _).mp
        (requests entry (cert.2.2 m eqs).2 f slot a active obs rs o)
  intro clean
  refine sufficient ok ready ?_
  intro m eqs f slot a active obs rs o
  obtain ⟨_,_,_,out,_⟩ := shape entry slot
  exact (dispatch dec ready slot out active _).mpr (clean a active obs rs o)

#print axioms applied
#print axioms success
#print axioms partition
#print axioms certificate
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
