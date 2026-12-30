import HostProjectedGoalPaths

/-! Find a generated equation for the actual result of any
    successfully completed execution within the checked control bound. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

variable {out : Answer Window (HostBox.Memory obs) Full.Value} {paths : List Path} {fuel : Nat}

theorem resultOrigin
    (priced : price p n c hint = some r) (space : Room a.budget fuel c r)
    (marked : Holds m.host.calls.live.store hint) (valid : Valid args m.host.calls.live.store env)
    (made : generate p n c hint env = some paths)
    (run : drive machine (engine obs a.oracle) p root a.budget fuel c m = .success out) :
    ∃ path ∈ paths, Goal.image out.value = Goal.inputs args path.parameter := by
  induction n generalizing c fuel paths hint r env m out with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨positive,possible⟩ := positive priced
      rw [drive] at run
      dsimp only at run
      rw [if_neg (by simp [space.paid positive])] at run
      split at run <;> try contradiction
      rename_i change effect
      obtain ⟨_,b,selected,agrees⟩ := events marked effect possible
      have align : Raw.step machine p a.budget change.advice c = next p c b :=
        (Controls.fits (by have := space.time; omega) (by have := space.stack; omega)).trans agrees
      split at run <;> try contradiction
      rename_i shape
      split at run <;> try contradiction
      · rename_i active silent
        have go : Go machine (engine obs a.oracle) p root a.budget c m change :=
          ⟨effect,shape,active,silent⟩
        obtain ⟨after,k,_,child,room⟩ := down priced space marked go
        obtain ⟨ys,part,sub⟩ := more made selected (by rw [← align]; exact active)
        rw [← align] at part
        cases rest : drive machine (engine obs a.oracle) p root a.budget fuel
            (Raw.step machine p a.budget change.advice c).state change.data with
        | rejected => rw [rest] at run; contradiction
        | success later =>
          rw [rest] at run
          cases run
          obtain ⟨path,mem,same⟩ := ih child room after
            (Post.step (oracle := a.oracle) valid effect) part rest
          exact ⟨path,sub mem,same⟩
      rename_i v returned hit
      split at run <;> try contradiction
      cases run
      obtain ⟨path,mem,target⟩ := exit made selected (by rw [← align]; exact returned)
      exact ⟨path,mem,delivered target valid effect hit⟩

#print axioms resultOrigin
end Makoto.S1.HostReserve.Projected.Post
