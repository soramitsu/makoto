import CoreVCNativeOutcomes

/-! Observe the S0 direct scalar subset of Ofuda 1. Fields unrelated
to the logical proof, such as the artifact and source paths, are not
interpreted here. Digest strings are read, not calculated. -/
namespace Makoto.S1.CoreVC.Native.Published
open Bridge NativeProof EvidenceReplay Windows Verify CoreJson
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Row where
  id : String
  kind : String
  goal : Bytes
  file : String

structure Index where
  core : Bytes
  base : Bytes
  rows : List Row

private def divergeKey := "par" ++ "tial"

def names : J → List String
  | .obj fields => fields.map Prod.fst
  | _ => []

def text (obj : J) (key : String) : Option String := do
  let .str value ← field obj key | none
  return value

def natural (obj : J) (key : String) : Option Nat := do
  let .nat value ← field obj key | none
  return value

def empty (obj : J) (key : String) : Bool :=
  match field obj key with
  | some (.arr []) => true
  | _ => false

def digest (obj : J) (key : String) : Option Bytes := do
  let s ← text obj key
  EvidenceRead.digest (.str s)

def cleanRow (j : J) : Bool :=
  names j == ["axioms","class","depends_on","evidence","goal","id","span","status"] &&
  empty j "axioms" && empty j "depends_on" && text j "status" == some "proved"

def decodeRow (j : J) : Option Row := do
  guard (cleanRow j)
  let _ ← text j "span"
  let key ← text j "evidence"
  let _ ← EvidenceRead.digest (.str key)
  return ⟨← text j "id", ← text j "class", ← digest j "goal", (key.drop 7).toString⟩

def profile (j : J) : Bool :=
  match field j "toolchain" with
  | none => false
  | some tool =>
    match field tool "kernel" with
    | none => false
    | some kernel =>
      names tool == ["build","intrinsic_contracts","kernel","makoto","portfolio","prelude",
        "proof_library","saniwa_profile","std","ukehi_rules"] &&
      names kernel == ["build","name","version"] &&
      text tool "saniwa_profile" == some "makoto-linear/4" && natural tool "ukehi_rules" == some 2 &&
      text kernel "name" == some "makoto-linear" && text kernel "version" == some "4" &&
      (digest tool "build").isSome && digest tool "build" == digest kernel "build"

def balanced (j : J) (n : Nat) : Bool :=
  match field j "summary" with
  | none => false
  | some s => names s == ["assumed","open","proved","total"] &&
      natural s "assumed" == some 0 && natural s "open" == some 0 &&
      natural s "proved" == some n && natural s "total" == some n

/-- This table uses the declaration-free definition prelude.
Its released identity is fixed for the supported profile. -/
def clean (j : J) (n : Nat) : Bool :=
  names j == ["artifact","assumptions","base","capabilities","codegen","core","definitions",
    "edition","entry_points","environment","examples","interfaces","intrinsics","obligations",
    "ofuda","package","package_policy",divergeKey,"sources","stage","summary","toolchain"] &&
  natural j "ofuda" == some 1 && text j "edition" == some "2027" && text j "stage" == some "S0" &&
  text j "definitions" == some "sha256:6ad32853a39239ba8faed87316232c3af2752e61b3981298d8bea8812167148f" &&
  empty j "assumptions" && empty j divergeKey && empty j "intrinsics" &&
  profile j && balanced j n

def entries (j : J) : Option (List J) := do
  let .arr rows ← field j "obligations" | none
  return rows

def decode (j : J) : Option Index := do
  let fields ← entries j
  let rows ← fields.mapM decodeRow
  let core ← digest j "core"
  let base ← digest j "base"
  if clean j rows.length then return ⟨core,base,rows⟩ else none

theorem map_clean {items : List J} {rows : List Row} (h : items.mapM decodeRow = some rows) :
    items.length = rows.length ∧ ∀ j ∈ items, cleanRow j = true := by
  induction items generalizing rows with
  | nil =>
    simp at h
    simp [h]
  | cons j js ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r,read,rs,rest,rfl⟩ := h
    have good : cleanRow j = true := by
      cases ok : cleanRow j
      · rw [decodeRow,ok] at read
        contradiction
      · rfl
    obtain ⟨len,all⟩ := ih rest
    simp [len,good]
    exact all

theorem decoded_clean {j : J} {h : Index} (ok : decode j = some h) :
    clean j h.rows.length = true ∧
      ∃ js, entries j = some js ∧ js.length = h.rows.length ∧ ∀ obj ∈ js, cleanRow obj = true := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨js,objs,rows,read,core,_,base,_,ok⟩ := ok
  split at ok <;> simp at ok
  subst h
  exact ⟨by assumption,js,objs,map_clean read⟩

#print axioms map_clean
#print axioms decoded_clean
end Makoto.S1.CoreVC.Native.Published
