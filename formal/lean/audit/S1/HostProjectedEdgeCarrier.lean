import HostProjectedCalleeAdmission

/-! Use a slice as a vector's logical carrier, recursively below
    boxes and sequence elements. The logical image has neither the
    storage identity nor the spare capacity of the vector. -/
namespace Makoto.S1.HostReserve.Projected.Edge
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
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

def carrier : Schema.Ty → Option Schema.Ty
  | .Unit => some .Unit
  | .Bool => some .Bool
  | .Int t => some (.Int t)
  | .Box t => (carrier t).map .Box
  | .Array t n => (carrier t).map (.Array · n)
  | .Vec t | .Slice t => (carrier t).map .Slice
  | .Option t => (carrier t).map .Option
  | _ => none

theorem carried {ty rep : Schema.Ty} (has : Static.Has p false ty v)
    (ok : carrier ty = some rep) : Goal.Fit p false rep (Goal.image v) := by
  induction has generalizing rep with
  | gap no => contradiction
  | unit => cases ok; simp [unit,Goal.image,Goal.label]; exact .unit
  | bit => cases ok; simp [Goal.image,Goal.label]; exact .bool
  | number _ => cases ok; simp [Goal.image,Goal.label]; exact .int (by simp)
  | box _ ih =>
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [Goal.image]
    exact .box (ih read)
  | array all ih =>
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [Goal.image,Goal.label]
    refine .list (by simp) ?_
    intro y mem
    obtain ⟨_,inside,rfl⟩ := List.mem_map.mp mem
    exact ih _ inside read
  | slice _ all ih | vec _ all ih =>
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [Goal.image,Goal.label]
    refine .slice (by simp) ?_
    intro y mem
    obtain ⟨_,inside,rfl⟩ := List.mem_map.mp mem
    exact ih _ inside read
  | none =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [Goal.image,Goal.label]
    exact .none
  | some _ ih =>
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [Goal.image,Goal.label]
    exact .some (ih read)
  | record | variant | refined => contradiction

#print axioms carried
end Makoto.S1.HostReserve.Projected.Edge
