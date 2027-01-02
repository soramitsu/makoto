import WindowsLaunchTape

/-! Each ordinary instruction has a unique next state on the single
    task. A successful return ends exploration at that very step. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C V : Type} [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {cfg : Raw.Config C} {a : Raw.Advice} {v : V}
    {xs : List (Answer V)} {s : System C V} {z : Draws.Leaf C V}

omit [DecidableEq V] in
theorem oneChoice (cmd : command cur p cfg = .ordinary) (x : Answer V)
    (xs : List (Answer V)) :
    Draws.choices cur p (solo 0 cfg) (script (x::xs)) = [⟨x,script xs,none⟩] := by
  have free : Draws.forks cur p (solo (V := V) 0 cfg) = false := by
    change (match command cur p cfg with | .spawn _ => true | _ => false) = _
    rw [cmd]
  have first : script (x :: xs) 1 = .step x (xs.foldr Draws.Script.step .done) := rfl
  have hit : (solo (V := V) 0 cfg).stack 1 = some cfg := rfl
  have idx : (solo (V := V) 0 cfg).pool.current.id = 1 := rfl
  simp only [Draws.choices,idx,hit,Option.isNone_some,Bool.false_eq_true,↓reduceIte,free,first]
  exact congrArg (fun i => [Draws.Choice.mk x i none]) (advance xs x)

theorem uniqueNext (cmd : command cur p cfg = .ordinary)
    (alone : a.moreTasks = false) (quiet : a.switches = false)
    (done : (Raw.step cur p b a cfg).status = .running ∨
      (Raw.step cur p b a cfg).status = .returned) (v : V) (c : Codes V) :
    Explore.successors cur p b c (solo 0 cfg) (encode v a) =
      [tick cur p b c (solo 0 cfg) (encode v a)] := by
  have same : advise (solo (V := V) 0 cfg).pool (encode v a) .ordinary = a := by
    change {a with moreTasks := false,switches := false} = a
    cases a
    simp only at alone quiet
    rw [alone,quiet]
  let step := Raw.step cur p b (advise (solo 0 cfg).pool (encode v a) (command cur p cfg)) cfg
  change Explore.commits cur p c (solo 0 cfg) (encode v a) (command cur p cfg) step =
    [commit cur p c (solo 0 cfg) (encode v a) (command cur p cfg) step]
  unfold step
  rw [cmd,same]
  rcases done with status | status <;>
    simp only [Explore.commits,Explore.moves,commit,transit,status] <;> rfl

theorem singleStep (cmd : command cur p cfg = .ordinary) {x : Answer V}
    (one : Explore.successors cur p b c (solo 0 cfg) x = [s])
    (rest : Draws.tree cur p b c xs.length (script xs) s = some [z]) :
    Draws.tree cur p b c (x::xs).length (script (x::xs)) (solo 0 cfg) =
      some [Draws.prepend 1 none z] := by
  rw [List.length_cons,Draws.tree]
  simp only [show (solo (V := V) 0 cfg).pool.stop = .live from rfl,oneChoice cmd]
  simp only [Explore.gather,one,rest,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

#print axioms oneChoice
#print axioms uniqueNext
#print axioms singleStep
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
