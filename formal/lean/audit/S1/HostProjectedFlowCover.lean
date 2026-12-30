import HostProjectedFlowOracle

/-! Certify a finite horizon even when the two allocation answers
    select different paths and consume different resources. The search
    does not check activation shape, return typing or ownership. These
    follow separately from the static continuation derivation. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {k : Spine Window} {x y : Window} {c : Config Window} {first : Bool}

abbrev Search (obs : Machine.Obs) := Config Window → HostBox.Memory obs → Bool

def attempt (p : Schema.Program) (f : Func) (b : Budget) (c : Config Window)
    (m : HostBox.Memory obs) (rest : Search obs) (grant : Bool) : Bool :=
  match effectAt machine (engine obs (fun _ => grant)) p f m c.live.stack with
  | .error _ => false
  | .ok d =>
    match d.result with
    | some _ => true
    | none => rest (Raw.step machine p b d.advice c).state d.data

def cover (obs : Machine.Obs) (p : Schema.Program) (f : Func) (b : Budget) : Nat → Search obs
  | 0,_,_ => false
  | fuel+1,c,m =>
    let tryAt := attempt p f b c m (cover obs p f b fuel)
    !spent machine b c && tryAt false && (!asks c.live.stack || tryAt true)

theorem covered (ready : Ready p f a c m)
    (checked : cover obs p f a.budget (n+1) c m = true) :
    spent machine a.budget c = false ∧
    ∃ d, effectAt machine (engine obs a.oracle) p f m c.live.stack = .ok d ∧
      (d.result = none →
        cover obs p f a.budget n (Raw.step machine p a.budget d.advice c).state d.data = true) := by
  obtain ⟨st,k,tick,rfl,_,route⟩ := ready
  let c := cursor a.fid tick k
  simp only [cover,Bool.and_eq_true,Bool.not_eq_true'] at checked
  let rest := cover obs p f a.budget n
  have trial : attempt p f a.budget c m rest (asks k && a.oracle m.next) = true := by
    cases flag : asks k && a.oracle m.next with
    | false => exact checked.1.2
    | true =>
      have yes := (Bool.and_eq_true_iff.mp flag).1
      simpa [cursor,yes] using checked.2
  refine ⟨checked.1.1,?_⟩
  unfold attempt at trial
  split at trial <;> try contradiction
  rename_i d hit
  refine ⟨d,(localEffect route a.oracle m).trans hit,?_⟩
  intro no
  rw [no] at trial
  exact trial

#print axioms covered
end Makoto.S1.HostReserve.Projected.Flow
