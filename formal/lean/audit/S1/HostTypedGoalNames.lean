import HostTypedBindingsPosition

/-! The logical term has a binder number but erases its preferred
    spelling. Recover names from the actual source quantifier or
    option arm. Local values are parameters of this comparison.
    A missing or ambiguous source spelling leaves the label open. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText.Canonical
open Schema Raw.Full Raw.Full.Goal
open NativeProof EvidenceReplay EvidenceWire CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5500000

structure Origin where
  id : Nat
  arm : Bool
  name : String
  pattern : Term

/-- Free variables stand for arguments, the result, or old values.
    Bound occurrences, operations and specification callees stay fixed. -/
def instanceOf : Term → Term → Bool
  | .var (.free ..),_ => true
  | .bin op a b,.bin k x y => decide (op = k) && instanceOf a x && instanceOf b y
  | .cons a b,.cons x y => instanceOf a x && instanceOf b y
  | .app i a,.app j b => i == j && instanceOf a b
  | .get _ a i,.get _ b j => instanceOf a b && instanceOf i j
  | .not a,.not b | .len a,.len b | .neg a,.neg b => instanceOf a b
  | .test c a,.test d b => c == d && instanceOf a b
  | x,y => decide (x = y)

def Origin.matches (x : Nat) (arm : Bool) (body : Term) (v : Origin) :=
  v.id == x && v.arm == arm && instanceOf v.pattern body

def recover (source : List Origin) (x : Nat) (arm : Bool) (body : Term) : Option String := do
  let [name] := ((source.filter (Origin.matches x arm body)).map Origin.name).eraseDups | none
  return s!"b{x/2}_{name}"

private def one (p : Schema.Program) (env : Env) (b : Binder) (arm : Bool) (a : Spec) :
    List Origin :=
  let n := named b.id
  match Raw.Full.Goal.render p (env.bind b.id (.var (.bound n))) true a with
  | some t => [⟨n,arm,b.name,t⟩]
  | none => []

/-- Match exactly the range and option binder positions used by the
    published questions, including ranges in a fallback arm. -/
private def rangeOrigin (p : Schema.Program) (env : Env) (a : Spec) :=
  match a.kind with
  | .Forall [b] body => if b.range.isSome then one p env b false body else []
  | _ => []

private def origin (p : Schema.Program) (env : Env) (a : Clause) :=
  match a.prop.kind with
  | .Match _ [⟨.Some (some b),body⟩,⟨.None,fallback⟩] =>
    one p env b true body ++ rangeOrigin p env fallback
  | _ => rangeOrigin p env a.prop

def origins (p : Schema.Program) : List Origin :=
  p.fns.flatMap fun f =>
    let slots := f.locals.zipIdx.map fun (l,i) => some (Term.var (.free i l.ty))
    let env : Env := ⟨slots,slots,some (.var (.free slots.length f.ret)),[]⟩
    let loops := (f.body.getD []).flatMap fun stmt =>
      match stmt.kind with
      | .While _ _ inv .. => inv
      | _ => []
    (f.requires ++ f.ensures ++ loops).flatMap (origin p env)

abbrev Scope := List (Raw.Full.Goal.Name × String)
abbrev Print := StateT Nat Option

def fresh (active : Scope) (wanted : String) : Print String := do
  if !active.any (·.2 == wanted) then return wanted
  let k ← get
  let some i := (List.range' k (active.length+1)).find? (fun i => !active.any (·.2 == s!"z{i}"))
    | failure
  set (i+1)
  return s!"z{i}"

/-- Every recovered spelling has a source and all matching templates
    agree on the same preferred name. No digest is used to choose it. -/
theorem recovered {xs : List Origin} {x : Nat} {arm : Bool} {body : Term} {s : String}
    (ok : recover xs x arm body = some s) :
    ∃ o ∈ xs, Origin.matches x arm body o = true ∧ s = s!"b{x/2}_{o.name}" ∧
      ∀ v ∈ xs, Origin.matches x arm body v = true → v.name = o.name := by
  unfold recover at ok
  split at ok <;> try contradiction
  rename_i name only
  cases ok
  have chosen : name ∈ (xs.filter (Origin.matches x arm body)).map Origin.name := by
    rw [← List.mem_eraseDups,only]
    simp
  obtain ⟨o,member,eq⟩ := List.mem_map.mp chosen
  obtain ⟨inside,matched⟩ := List.mem_filter.mp member
  refine ⟨o,inside,matched,by rw [eq],?_⟩
  intro v inList hit
  have agrees : v.name ∈ (xs.filter (Origin.matches x arm body)).map Origin.name :=
    List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨inList,hit⟩,rfl⟩
  rw [← List.mem_eraseDups,only] at agrees
  exact (List.mem_singleton.mp agrees).trans eq.symm

#print axioms recovered
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText.Canonical
