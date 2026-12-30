import HostProjectedGoalControl

/-! Identify the emitted source parameter at the actual return PC.
    The stack result comes from the read before the operand is consumed. -/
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

structure Path where
  site : Nat
  parameter : Nat
  deriving DecidableEq, Repr

def target (env : Lengths.Origin) : Spine Window → Option Path
  | .block w :: _ => do
    let (stmt,_) ← machine.fetch w
    let .Return (some arg) := stmt.kind | none
    let l ← Lengths.operand arg
    return ⟨stmt.site,← env l⟩
  | _ => none

theorem answer {state : Calls.State} {u : Calls.Change}
    (ok : Calls.answer p state t w = .ok u) (hit : u.result = some v) : w = v := by
  unfold Calls.answer at ok
  split at ok
  · cases ok; exact Option.some.inj hit
  simp only [bindOk,mustOk,reqOk,Prod.exists,pureOk] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  contradiction

theorem result (ok : perform oracle p m (.Return (some o)) = .ok d)
    (hit : d.result = some v) (src : Lengths.operand o = some i) :
    m.host.calls.live.store.locals[i]? = some v := by
  change simple m (Calls.perform p m.host.calls (.Return (some o))) = .ok d at ok
  cases ret : Calls.perform p m.host.calls (.Return (some o)) with
  | error => rw [ret] at ok; contradiction
  | ok u =>
    rw [ret] at ok
    cases ok
    simp only [Calls.perform,bindOk,mustOk,reqOk,Prod.exists] at ret
    obtain ⟨_,_,_,_,_,_,read,done⟩ := ret
    cases answer done hit
    exact Lengths.sourceSlot src read

theorem delivered {path : Path} (atPC : target env stack = some path)
    (valid : Valid args m.host.calls.live.store env)
    (effect : effectAt machine (engine obs oracle) p root m stack = .ok d)
    (hit : d.result = some v) : Goal.image v = Goal.inputs args path.parameter := by
  unfold target at atPC
  split at atPC <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at atPC
  obtain ⟨stmt,w,fetch,use⟩ := atPC
  split at use <;> try contradiction
  rename_i o ret
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at use
  obtain ⟨l,read,j,known,rfl⟩ := use
  simp only [effectAt,fetch,ret] at effect
  have same := valid l j known
  rw [result (p := p) (oracle := oracle) (o := o) effect hit read,Option.map_some] at same
  exact Option.some.inj same

#print axioms answer
#print axioms result
#print axioms delivered
end Makoto.S1.HostReserve.Projected.Post
