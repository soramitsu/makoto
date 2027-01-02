import WindowsLaunchTape
import HostTypedClockRun

/-! A clock reading never asks for a task allocation. In particular a
    sleep may switch without consulting the draw stream. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
open Schema HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {q : Raw.Config C}
    {b : Raw.Budget} {c : Codes Raw.Full.Value} {t : Clock.Meter} {r : Clock.Reading}
    {xs : List (Answer Raw.Full.Value)} {s : System C Raw.Full.Value}
    {z : Draws.Leaf C Raw.Full.Value}

def leaf (seed : Seed) (t : Clock.Meter) (v : Raw.Full.Value) (ticks count : Nat) :
    Draws.Leaf C Raw.Full.Value :=
  ⟨Clock.terminal seed t v ticks,script [],List.replicate count 1,[]⟩

theorem oneChoice (cmd : command cur p q = r.op) (x : Answer Raw.Full.Value)
    (xs : List (Answer Raw.Full.Value)) :
    Draws.choices cur p (Clock.single 0 t q) (script (x::xs)) = [⟨x,script xs,none⟩] := by
  have free : Draws.forks cur p (Clock.single 0 t q) = false := by
    change (match command cur p q with | .spawn _ => true | _ => false) = _
    rw [cmd]
    cases r <;> rfl
  have first : script (x :: xs) 1 = .step x (xs.foldr Draws.Script.step .done) := rfl
  have hit : (Clock.single 0 t q).stack 1 = some q := rfl
  have idx : (Clock.single 0 t q).pool.current.id = 1 := rfl
  simp only [Draws.choices,idx,hit,Option.isNone_some,Bool.false_eq_true,↓reduceIte,free,first]
  exact congrArg (fun i => [Draws.Choice.mk x i none]) (advance xs x)

theorem singleStep (cmd : command cur p q = r.op) {x : Answer Raw.Full.Value}
    (one : Explore.successors cur p b c (Clock.single 0 t q) x = [s])
    (rest : Draws.tree cur p b c xs.length (script xs) s = some [z]) :
    Draws.tree cur p b c (x::xs).length (script (x::xs)) (Clock.single 0 t q) =
      some [Draws.prepend 1 none z] := by
  rw [List.length_cons,Draws.tree]
  simp only [show (Clock.single 0 t q).pool.stop = .live from rfl,oneChoice cmd]
  simp only [Explore.gather,one,rest,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

#print axioms oneChoice
#print axioms singleStep
end Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
