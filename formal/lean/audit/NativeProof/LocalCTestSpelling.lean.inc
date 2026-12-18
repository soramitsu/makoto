import LocalCTestSites

/-!
Spell the exact caller and generated conditions from their scalar
bindings. Parentheses in the generated C are significant here, even
when unnecessary to its semantics. A missing original means that
the entire measurement condition was added.
-/
namespace NativeProof.LocalCTest

private def slot (site a b : Nat) (arg : Bool) : Scalar → Option String
  | .lit 0 => some "0"
  | .lit 1 => some "UINT32_C(1)"
  | .field p 8 8 => if p = a then some "((*v0)).len" else none
  | .field p 16 8 => if p = a then some (if site = 41 then "x->cap" else "((*v0)).cap") else none
  | .load p n =>
    match site, n with
    | 1, 8 | 10, 8 => if p = a then some "insert" else none
    | 2, 1 => if p = a then some "(v6).tag" else none
    | 3, 1 | 5, 4 => if p = a then some "(v5).tag" else none
    | 4, 1 => if p = a then some "v4" else none
    | 6, 1 => if p = a then some "v18" else none
    | 7, 4 | 8, 4 => if p = a then some "error" else none
    | 7, 1 => if p = b+8 then some "r.u.v0.f0.tag" else none
    | 9, 1 => if p = a then some "old.tag" else none
    | 11, 4 => if p = a then some "hit" else none
    | 31, 8 => if p = b then some (if arg then "v1" else "(v1)") else none
    | 32, 8 => if p = b then some "at" else none
    | _, _ => none
  | _ => none

private def spell (site a b : Nat) : Test → Option String
  | .truth x => slot site a b false x
  | .neg t => do return "!" ++ (← spell site a b t)
  | .eq l r => do return (← slot site a b false l) ++ " == " ++ (← slot site a b false r)
  | .lt l r => do return (← slot site a b false l) ++ " < " ++ (← slot site a b false r)
  | .ge l r => do return (← slot site a b false l) ++ " >= " ++ (← slot site a b false r)
  | .both l r => do return (← spell site a b l) ++ " && " ++ (← spell site a b r)
  | .guard i t => do return "local_guard(" ++ toString i ++ ", !!(" ++ (← spell site a b t) ++ "))"
  | .limit i l r t => do
    return "local_limit(" ++ toString i ++ ", " ++ (← slot site a b true l) ++ ", " ++
      (← slot site a b true r) ++ ", !!(" ++ (← spell site a b t) ++ "))"
  | _ => none

def renderBound (site a b : Nat) (original : Bool) : Option String := do
  let t ← siteTest site a b
  if original && additional site then none
  else spell site a b (if original then erase t else t)

def renderSite (site : Nat) (original : Bool) : Option String :=
  renderBound site 16 48 original

def siteSources : List (Nat × Option String × String) := [
  (1, some "insert", "local_guard(1, !!(insert))"),
  (2, some "(v6).tag", "local_guard(2, !!((v6).tag))"),
  (3, some "(v5).tag", "local_guard(3, !!((v5).tag))"),
  (4, some "v4", "local_guard(4, !!(v4))"),
  (5, some "(v5).tag == UINT32_C(1)", "local_guard(5, !!((v5).tag == UINT32_C(1)))"),
  (6, some "v18", "local_guard(6, !!(v18))"),
  (7, none, "local_guard(7, !!(!error && r.u.v0.f0.tag))"),
  (8, some "!error", "local_guard(8, !!(!error))"),
  (9, none, "local_guard(9, !!(old.tag))"),
  (10, some "!insert", "local_guard(10, !!(!insert))"),
  (11, some "hit", "local_guard(11, !!(hit))"),
  (28, some "((*v0)).len >= ((*v0)).cap",
    "local_limit(28, ((*v0)).len, ((*v0)).cap, !!(((*v0)).len >= ((*v0)).cap))"),
  (31, some "(v1) < ((*v0)).len", "local_limit(31, v1, ((*v0)).len, !!((v1) < ((*v0)).len))"),
  (32, some "at >= ((*v0)).len", "local_limit(32, at, ((*v0)).len, !!(at >= ((*v0)).len))"),
  (41, some "x->cap", "local_limit(41, x->cap, 0, !!(x->cap))")]

theorem matchesSites : ∀ row ∈ siteSources,
    renderSite row.1 true = row.2.1 ∧ renderSite row.1 false = some row.2.2 := by
  decide +kernel

theorem matchesBound (a b : Nat) (row : Nat × Option String × String) (hit : row ∈ siteSources) :
    renderBound row.1 a b true = row.2.1 ∧ renderBound row.1 a b false = some row.2.2 := by
  simp only [siteSources, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp [renderBound, siteTest, additional, spell, slot, erase] <;> rfl

run_cmd do
  checkNativeProofAxioms ``matchesSites
  checkNativeProofAxioms ``matchesBound

end NativeProof.LocalCTest
