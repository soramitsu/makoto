import LocalRoute

/-!
An instruction names a site and one source per field. A source is the
site and field of a preceding instruction. Site zero reads an initial
input, the saved bucket field or the zero initializer. Evaluation has
no access to observed intermediate bytes or the expected owners.
-/
namespace NativeProof.LocalCode
open LocalRoute (Step Origin Wire root parent check link)

abbrev Ref := Nat × Nat
abbrev Instr := Nat × List Ref
abbrev Image := Nat × List Nat
abbrev Inputs := Origin → Nat

def read (env : Inputs) (seen : List Image) (site j : Nat) (p : Ref) : Option Nat :=
  if p.1 = 0 then
    if p.2 = j then (root site j).map env else none
  else do
    let a ← seen.find? (fun a => a.1 == p.1)
    a.2[p.2]?

def fields (env : Inputs) (seen : List Image) (site j : Nat) : List Ref → Option (List Nat)
  | [] => some []
  | p :: ps => do
    let x ← read env seen site j p
    let xs ← fields env seen site (j+1) ps
    return x :: xs

-- Prepend only after reading every source. In particular an assignment
-- to just one field may read the other field from the preceding entry.
def run (env : Inputs) (seen : List Image) : List Instr → Option (List Image)
  | [] => some []
  | a :: rest => do
    let xs ← fields env seen a.1 0 a.2
    let result := (a.1, xs)
    let tail ← run env (result::seen) rest
    return result :: tail

def ref (w : Wire) : Ref := (w.source,w.index)
def code (a : Step) : Instr := (a.site,a.wires.map ref)
def image (env : Inputs) (a : Step) : Image :=
  (a.site,a.wires.map (fun w => env w.origin))

-- The route checker has no need for a source index at a root.
-- A root at field j must declare that same field in the input.
def canonical (a : Step) := a.wires.zipIdx.all (fun z => z.1.source != 0 || z.1.index == z.2)

variable {env : Inputs} {seen steps : List Step} {a : Step} {w : Wire}
  {j site : Nat} {ws : List Wire}

theorem lookup :
    (seen.map (image env)).find? (fun x => x.1 == site) = (parent seen site).map (image env) := by
  induction seen with
  | nil => rfl
  | cons x xs ih =>
    unfold parent at *
    simp only [List.map_cons, List.find?_cons]
    have eq : (image env x).1 = x.site := rfl
    rw [eq]
    cases x.site == site with
    | false => exact ih
    | true => rfl

theorem one (env : Inputs) (valid : link seen a j w = true)
    (zero : w.source = 0 → w.index = j) :
    read env (seen.map (image env)) a.site j (ref w) = some (env w.origin) := by
  unfold link at valid
  by_cases top : w.source = 0
  · rw [if_pos top] at valid
    simp [read, ref, top, zero top, of_decide_eq_true valid]
  rw [if_neg top] at valid
  cases h : parent seen w.source with
  | none => rw [h] at valid; contradiction
  | some b =>
    rw [h] at valid
    have hit : (b.wires[w.index]?).map Wire.origin = some w.origin := of_decide_eq_true valid
    obtain ⟨u,atU,same⟩ := Option.map_eq_some_iff.mp hit
    simp only [read, ref, if_neg top, lookup, h, Option.map_some]
    change (b.wires.map (fun w => env w.origin))[w.index]? = some (env w.origin)
    rw [List.getElem?_map, atU, Option.map_some, same]

theorem list (env : Inputs) (valid : ∀ i u, ws[i]? = some u →
    link seen a (j+i) u = true ∧ (u.source = 0 → u.index = j+i)) :
    fields env (seen.map (image env)) a.site j (ws.map ref) =
      some (ws.map (fun w => env w.origin)) := by
  induction ws generalizing j with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨first,zero⟩ := valid 0 v rfl
    have rest := ih (j := j+1) (by
      intro i u atU
      rw [Nat.add_right_comm j 1 i, Nat.add_assoc]
      exact valid (i+1) u (by simpa using atU))
    rw [Nat.add_zero] at first
    simp only [List.map_cons, fields, one env first zero, rest]
    rfl

theorem replay (env : Inputs) (ok : check seen steps = true)
    (normal : steps.all canonical = true) :
    run env (seen.map (image env)) (steps.map code) = some (steps.map (image env)) := by
  induction steps generalizing seen with
  | nil => rfl
  | cons a steps ih =>
    simp only [check, Bool.and_eq_true] at ok
    simp only [List.all_cons, Bool.and_eq_true] at normal
    have words := list (a := a) (seen := seen) (ws := a.wires) (j := 0) env (by
      intro i w h
      rw [Nat.zero_add]
      refine ⟨List.all_eq_true.mp ok.1.1 (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr h), ?_⟩
      intro top
      have clean := List.all_eq_true.mp normal.1 (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr h)
      simpa [top] using clean)
    have tail := ih ok.2 normal.2
    rw [List.map_cons] at tail
    rw [List.map_cons, run]
    simp only [code, words]
    change (do
      let ys ← run env (image env a :: seen.map (image env)) (steps.map code)
      return image env a :: ys) = _
    rw [tail]
    rfl

theorem malformed :
    let e : Inputs := fun _ => 0
    run e [] [(1,[(0,0)]), (2,[(0,0)])] = some [(1,[0]),(2,[0])] ∧
    run e [] [(3,[(1,0)]), (1,[(0,0)])] = none ∧
    run e [] [(1,[(0,0)]), (3,[(1,1)])] = none ∧
    run e [] [(1,[(0,1)])] = none ∧
    run e [] [(3,[(0,0)])] = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``lookup
  checkNativeProofAxioms ``one
  checkNativeProofAxioms ``list
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``malformed

end NativeProof.LocalCode
