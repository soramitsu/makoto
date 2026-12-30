import HostProjectedReturn

/-! The result of a checked body records its exact time and history,
    resource exhaustion, or the live prefix ending at an out-of-range
    subscript. No other outcome is admitted. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open StaticBox.Lap.Nested
open StaticBox HostBox
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {site fuel tick fid : Nat} {loc : Schema.Span} {x next : Window}
    {bytes : List UInt8} {code : Block}

inductive Complete (p : Schema.Program) (f : Func) (a : Request obs)
    (code : Block) (x : Window) (m : HostBox.Memory obs) (fuel tick : Nat) :
    HostBox.Result obs → Prop where
  | done {ans : Answer Window (HostBox.Memory obs) Full.Value}
      (time : ans.state.ticks = tick + code.length)
      (history : ans.history.length = code.length)
      (typed : Static.Has p false f.ret ans.value) : Complete p f a code x m fuel tick (.success ans)
  | limit {site ticks : Nat}
      (short : fuel < code.length ∨ a.budget.steps < tick + code.length) :
      Complete p f a code x m fuel tick (.rejected .limit site ticks)
  | bounds {n site : Nat} {k : StmtKind} {loc : Schema.Span}
      {w v : Window} {u : Static.St} {z : HostBox.Memory obs}
      (room : n < fuel ∧ tick + n < a.budget.steps)
      (path : Live machine (engine obs a.oracle) p f a.budget n
        (Across.point a.fid x [] [] tick) m (Across.point a.fid w [] [] (tick+n)) z)
      (ready : Context p f a u z)
      (slot : code[n]? = some ⟨k,site,loc⟩)
      (found : machine.fetch w = some (⟨k,site,loc⟩,v))
      (bad : BadIndex z k) (reject : perform a.oracle p z k = .error .bounds) :
      Complete p f a code x m fuel tick (.rejected .bounds site (tick+n+1))

theorem Complete.more {r : HostBox.Result obs}
    (later : Complete p f a code next z fuel (tick+1) r)
    (go : Go machine (engine obs a.oracle) p f a.budget
      (Across.point a.fid x [] [] tick) m {data := z})
    (state : (Raw.step machine p a.budget {} (Across.point a.fid x [] [] tick)).state =
      Across.point a.fid next [] [] (tick+1))
    (stmt : Schema.Stmt) :
    Complete p f a (stmt :: code) x m (fuel+1) tick (r.before {data := z}) := by
  cases later with
  | done time history typed =>
    simp only [Full.Outcome.before]
    refine Complete.done ?_ ?_ typed
    · simp only [time,List.length_cons]; omega
    · simp [history]
  | limit short =>
    apply Complete.limit
    rw [List.length_cons]
    omega
  | @bounds n site op loc w v u t room path ready slot found bad reject =>
    have eq : tick+1+n = tick+(n+1) := by omega
    rw [eq] at path
    simp only [Full.Outcome.before,eq]
    refine Complete.bounds (n := n+1) (w := w) (by omega) (Live.more go ?_) ready
      ?_ found bad reject
    · dsimp only
      rw [state]
      exact path
    · rw [List.getElem?_cons_succ]
      exact slot

#print axioms Complete.more
end Makoto.S1.HostReserve.Projected
