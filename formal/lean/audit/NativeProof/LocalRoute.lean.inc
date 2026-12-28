import LocalPlan

/-!
The five paths through the direct insert and erase helpers. A site
number names an observation in local_probes/sites.tsv. All incoming edges
name an earlier observation of the same descriptor, except at the two
inputs, the two saves from bucket memory and the zero initializer.
Ordinals count nonlocal markers in the shared log within this call.
-/
namespace NativeProof.LocalRoute
open LocalPlan (Row plan)

inductive Origin where
  | key | value | removed | prior | zero
  deriving DecidableEq, Repr

def owner (r : Row) : Origin → Nat
  | .key => r.key
  | .value => r.value
  | .removed => r.first
  | .prior => r.prior
  | .zero => 0

structure Wire where
  origin : Origin
  source : Nat
  index : Nat
  deriving DecidableEq, Repr

structure Step where
  site : Nat
  tick : Nat
  ordinal : Nat
  wires : List Wire
  -- A reference repeats the address of an earlier object or its field.
  base : Nat
  offset : Nat
  deriving DecidableEq, Repr

def Step.owners (r : Row) (a : Step) := a.wires.map (fun w => owner r w.origin)

def atSite (site t n : Nat) (ws : List Wire) (base := 0) (offset := 0) : Step :=
  ⟨site,t,n,ws,base,offset⟩

def one (site t n : Nat) (o : Origin) (src : Nat) (idx := 0) (base := 0) : Step :=
  atSite site t n [⟨o,src,idx⟩] base

def charge (id : Nat) := if id = 0 then 0 else 1

def dropKey (t n : Nat) (o : Origin) (src : Nat) :=
  [one 40 t n o src 0 src, one 41 t n o 40 0 40]

def dropEntry (t n : Nat) (o v : Origin) (src key : Nat) :=
  let d := charge key
  [atSite 39 t n [⟨o,src,0⟩, ⟨v,src,1⟩] src] ++ dropKey t n o 39 ++
    [atSite 41 (t+d) (n+d) [⟨v,39,1⟩] 39 24]

def insert (r : Row) : List Step :=
  let t := r.start
  let n := if r.ready = t then 3 else if r.ready = t+1 then 4 else 6
  [one 4 t 1 .value 2,
   atSite 5 t 2 [⟨.key,3,0⟩, ⟨.value,4,0⟩],
   atSite 6 t 2 [⟨.key,5,0⟩, ⟨.value,5,1⟩],
   atSite 7 t 2 [⟨.key,6,0⟩, ⟨.value,6,1⟩],
   atSite 8 r.ready n [⟨.key,7,0⟩, ⟨.value,7,1⟩] 7] ++
    if r.kind = 1 then dropEntry t n .key .value 8 r.key else []

def replace (r : Row) : List Step :=
  let t := r.start
  let n := 4 + charge r.key
  [one 4 t 1 .value 2, one 9 t 2 .value 4, one 10 t 2 .value 9,
   one 11 t 3 .prior 0, one 12 t 3 .value 10 0 10, one 13 t 4 .prior 11,
   one 14 t 4 .prior 13, one 15 t 4 .prior 14, one 16 t 4 .prior 15,
   one 17 t 4 .prior 16, one 18 t 4 .prior 17, one 19 t 4 .prior 18,
   one 20 t 4 .prior 19, one 21 t 4 .prior 20, one 22 t 4 .key 3 0 3] ++
  dropKey t 4 .key 22 ++
  [one 23 r.finish n .prior 21, one 24 r.finish n .prior 23,
   one 41 r.finish (n+1) .prior 24 0 24]

def erase (r : Row) : List Step :=
  let t := r.start
  let n := 5 + charge r.first
  let d := charge r.key
  let pair := fun src => [Wire.mk .removed src 0, Wire.mk .prior src 1]
  [atSite 25 t 3 (pair 0), atSite 26 t 5 (pair 25) 25,
   atSite 27 t 5 (pair 26), atSite 28 t 5 (pair 27),
   atSite 29 t 5 (pair 28), atSite 30 t 5 (pair 29),
   one 31 t 5 .zero 0, one 32 t 5 .zero 31, one 33 t 5 .prior 30 1,
   atSite 34 t 5 [⟨.removed,30,0⟩, ⟨.zero,32,0⟩] 30,
   one 35 t 5 .prior 33, one 36 t 5 .prior 35, one 37 t 5 .prior 36] ++
  dropEntry t 5 .removed .zero 34 r.first ++
  [one 38 r.finish n .prior 37, one 24 r.finish n .prior 38] ++
  dropKey r.finish (n+1) .key 1 ++
  [one 41 (r.finish+d) (n+1+d) .prior 24 0 24]

def program (r : Row) : List Step :=
  [one 1 r.start 1 .key 0, one 2 r.start 1 .value 0,
   one 3 r.start 1 .key 1 0 (if r.kind = 0 ∨ r.kind = 4 then 1 else 0)] ++
  match r.kind with
  | 0 => dropKey r.finish 3 .key 1
  | 1 | 2 => insert r
  | 3 => replace r
  | _ => erase r

def allSteps := plan.flatMap program

theorem inventory :
    allSteps.length = 548 ∧ (allSteps.flatMap Step.wires).length = 693 ∧
    (List.range 41).all (fun i => allSteps.any (fun a => a.site == i+1)) = true ∧
    (allSteps.filter (fun a => a.site == 24)).length = 16 ∧
    (allSteps.filter (fun a => a.site == 39)).length = 15 ∧
    (allSteps.filter (fun a => a.site == 40)).length = 35 ∧
    (allSteps.filter (fun a => a.site == 41)).length = 66 := by
  decide +kernel

-- Duplicated destructor site numbers are legitimate. Refer only to an
-- earlier occurrence, looking back from this instruction, never forward.
def parent (seen : List Step) (site : Nat) := seen.find? (fun a => a.site == site)

def root (site j : Nat) : Option Origin :=
  match site,j with
  | 1,0 => some .key
  | 2,0 => some .value
  | 11,0 => some .prior
  | 25,0 => some .removed
  | 25,1 => some .prior
  | 31,0 => some .zero
  | _,_ => none

def link (seen : List Step) (a : Step) (j : Nat) (w : Wire) : Bool :=
  if w.source = 0 then decide (root a.site j = some w.origin)
  else match parent seen w.source with
    | none => false
    | some p => decide ((p.wires[w.index]?).map Wire.origin = some w.origin)

def check (seen : List Step) : List Step → Bool
  | [] => true
  | a :: rest =>
    (a.wires.zipIdx.all fun (w,j) => link seen a j w) &&
    (a.base == 0 || (parent seen a.base).isSome) && check (a::seen) rest

theorem connected : ∀ r ∈ plan, check [] (program r) = true := by decide +kernel

theorem controls :
    check [] [(one 1 0 1 .key 0), (one 2 0 1 .value 0), (one 3 0 1 .key 2)] = false ∧
    check [] [(one 3 0 1 .key 1), (one 1 0 1 .key 0)] = false ∧
    check [] [(one 11 0 1 .prior 0), (one 13 0 2 .prior 11 1)] = false ∧
    check [] [one 31 0 1 .prior 0] = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``connected
  checkNativeProofAxioms ``controls

end NativeProof.LocalRoute
