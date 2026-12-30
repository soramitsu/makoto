import TaskSelectionCovered

/-! Every dispatch in a checked launch can be enumerated. The same
    property is retained by each worker and each resumed parent. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Obs} {bytes : List UInt8} {b : Raw.Budget}
    {fuel i n : Nat} {plan : TaskProgram.Plan}

variable {fallback : Nat} {test : Nat → Bool}

variable {a : Input} {q : Pc} {f : Func} {c : Control} {s : State}
    {testC : VC.Test Raw.Window} {d : X Change}

variable {x : Frame Pc} {r : Tasks.Pool (Frame Pc) (Payload obs)} {t : Nat}

def Continues (p : Schema.Program) (obs : Obs) :
    Tasks.Action (Frame Pc) (Payload obs) Raw.Full.Fault → Prop
  | .next y => Covered p obs y
  | .host _ k => ∀ v, Covered p obs (k v)
  | .ret _ | .fault _ => True
  | .spawn _ child k => Covered p obs child ∧ ∀ id, Covered p obs (k id)
  | .join _ _ k => ∀ v, Covered p obs (k v)
  | _ => False

theorem issued (ok : program p a obs false (accepted test) = true)
    (before : Covered p obs x) :
    Continues p obs (dispatch p (driver a fallback obs) x) := by
  cases x with
  | failed | delivered => trivial
  | task pc =>
    cases pc with
    | start => exact ⟨trivial,fun _ => trivial⟩
    | worker => exact started ok
    | wait => exact fun _ => trivial
    | done | report | invalid => trivial
  | active pc f b n c s =>
    obtain ⟨u,h⟩ := before
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨room,_,rest⟩ := permitted (q := pc) h
      rw [dispatch,if_neg (Bool.eq_false_iff.mp room)]
      exact fun x => rest _ _

theorem offered (before : Covered p obs x) :
    let D := driver a fallback obs
    ∃ xs, alternatives (machine p D) (Explore.answers p D) r i t x
        (dispatch p D x) = some xs := by
  dsimp only
  cases x with
  | failed | delivered => exact ⟨_,rfl⟩
  | task pc => cases pc <;> exact ⟨_,rfl⟩
  | active pc f b n c s =>
    obtain ⟨u,h⟩ := before
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨room,quiet,_⟩ := permitted (q := pc) h
      simp only [dispatch,room,quiet,Bool.false_eq_true,if_false,alternatives,
        Explore.answers,Option.map_some]
      exact ⟨_,rfl⟩

#print axioms issued
#print axioms offered
end Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
