import HostProjectedDutyStart

/-! Use the slice carrier for projected parameters when the standard
    entry shape is unavailable. Only the checked unsigned lower bound
    is added to this environment. No capacity bound is presumed. -/
namespace Makoto.S1.HostReserve.Projected.Duty
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site used : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {gs : List Goal.Obligation}
    {v : Goal.View} {ρ : Goal.Valuation} {e l h : Spec} {term : Goal.Term} {σ τ : Goal.Sym}
    {cs : List Clause} {view : Nat → Goal.Image} {env : Lengths.Origin} {stack : Spine Window}

def lower (f : Func) := (Edge.binders f).filterMap fun b =>
  if b.ty = .Int .Usize then some (Goal.Term.bin .le (.int 0) (.var b.name)) else none

theorem nonnegative [Goal.Meaning] {d : Schema.Ty} {a : Full.Value}
    (typed : Static.Has p false d a) (read : Edge.carrier d = some (.Int .Usize)) :
    0 ≤ (Goal.image a).num := by
  have eq : d = .Int .Usize := by
    cases d <;> simp [Edge.carrier,Option.map_eq_some_iff] at read
    cases read; rfl
  subst d
  cases typed with
  | gap no => contradiction
  | number valid =>
    simpa [Goal.low,Data.signed,Goal.image,Goal.label,Goal.Image.num] using
      ((Goal.between _ _).mp valid).1

theorem vector [Goal.Meaning] (good : Goal.Suits p f args) :
    Entered p args (state f (lower f)) := by
  have each : ∀ b ∈ Edge.binders f,
      Goal.Fit p false b.ty (Edge.valuation args b.name) ∧
      (b.ty = .Int .Usize → 0 ≤ (Edge.valuation args b.name).num) := by
    intro b mem
    obtain ⟨i,lt,hit⟩ := List.mem_filterMap.mp mem
    simp only [Edge.binder,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨d,slot,ty,read,rfl⟩ := hit
    have bound : i < args.length := by rw [good.count]; exact List.mem_range.mp lt
    have val := List.getElem?_eq_getElem bound
    have has := good.typed i _ d val slot
    simp [Edge.valuation,Goal.inputs,val]
    exact ⟨Edge.carried has read,fun eq => nonnegative has (eq ▸ read)⟩
  refine ⟨fun b mem => (each b mem).1,?_,Edge.shows (root := f) (env := some)
    (fun _ _ eq => by cases eq; rfl) f.params.length⟩
  intro w inside
  obtain ⟨b,mem,found⟩ := List.mem_filterMap.mp inside
  split at found
  · cases found
    exact Goal.Term.holdsLe.mpr ((each b mem).2 ‹_›)
  contradiction

#print axioms nonnegative
#print axioms vector
end Makoto.S1.HostReserve.Projected.Duty
