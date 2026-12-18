import LocalCDirectSplice

/-!
Local declaration evidence for the type underlying each sample, including
the two different v1 arguments and all three x arguments. The spelling
of the base type comes from the same constructor as the width/offset.
The permitted lexical intervals are part of the fixture description.
The independent compiler assertions additionally check name resolution.
-/
namespace NativeProof.LocalCDirect
open LocalCSource (File atLine)
open LocalCSplice LocalCSample

def baseType : Shape → String
  | .key => "mk_s5"
  | .vector => "mk_vec_uint8_t"
  | .pair => "mk_s6"
  | .value => "mk_opt_mk_vec_uint8_t"
  | .result => "mk_e8"

structure Decl where
  driver : Bool
  line : Nat
  last : Nat
  shape : Shape
  pointer : Bool
  names : List String
  start : String
  tail : String

def Decl.text (d : Decl) :=
  d.start ++ baseType d.shape ++ (if d.pointer then " *" else " ") ++
    String.intercalate ", " d.names ++ d.tail

def decls : List Decl := [
  ⟨false, 200, 201, .key, true, ["x"],
    "static void mk_drop_mk_s5(", ") {"⟩,
  ⟨false, 204, 205, .vector, true, ["x"],
    "static void mk_drop_mk_vec_uint8_t(", ") {"⟩,
  ⟨false, 222, 223, .pair, true, ["x"],
    "static void mk_drop_mk_s6(", ") {"⟩,
  ⟨false, 1051, 1104, .key, false, ["v1"],
    "static mk_e8 mk_fn22(mk_s4 *restrict v0, ", ", mk_vec_uint8_t v2) {"⟩,
  ⟨false, 1051, 1104, .vector, false, ["v2"],
    "static mk_e8 mk_fn22(mk_s4 *restrict v0, mk_s5 v1, ", ") {"⟩,
  ⟨false, 1056, 1104, .result, false, ["v7", "v13", "v20", "v22"],
    "    MK_UNUSED_LOCAL ", ";"⟩,
  ⟨false, 1057, 1104, .value, false, ["v12", "v21"],
    "    MK_UNUSED_LOCAL ", ";"⟩,
  ⟨false, 1059, 1104, .pair, false, ["v15"],
    "    MK_UNUSED_LOCAL ", ";"⟩,
  ⟨false, 1061, 1104, .vector, false, ["v10", "v11"],
    "    MK_UNUSED_LOCAL ", ";"⟩,
  ⟨false, 1159, 1205, .key, true, ["v1"],
    "static mk_opt_mk_vec_uint8_t mk_fn24(mk_s4 *restrict v0, ", ") {"⟩,
  ⟨false, 1163, 1205, .value, false, ["v6", "v15"],
    "    MK_UNUSED_LOCAL ", ";"⟩,
  ⟨false, 1165, 1205, .pair, false, ["v9", "v10"],
    "    MK_UNUSED_LOCAL ", ";"⟩,
  ⟨false, 1166, 1205, .vector, false, ["v11", "v12", "v13", "v14"],
    "    MK_UNUSED_LOCAL ", ";"⟩,
  ⟨false, 1187, 1192, .vector, false, ["previous"],
    "            ", " = v10.f1;"⟩,
  ⟨false, 1291, 1331, .pair, false, ["v1"],
    "static mk_e9 mk_fn28(mk_vec_mk_s6 *restrict v0, ", ") {"⟩,
  ⟨false, 1333, 1350, .pair, false, ["v1"],
    "static uint8_t mk_fn29(mk_vec_mk_s6 *restrict v0, ", ") {"⟩,
  ⟨false, 1352, 1374, .vector, false, ["v1"],
    "static mk_vec_uint8_t mk_fn30(mk_s6 *restrict v0, ", ") {"⟩,
  ⟨false, 1356, 1374, .vector, false, ["v4"],
    "    ", ";"⟩,
  ⟨false, 1358, 1374, .vector, false, ["v5"],
    "    ", ";"⟩,
  ⟨false, 1362, 1370, .vector, false, ["previous"],
    "        ", " = (*v0).f1;"⟩,
  ⟨false, 1376, 1392, .vector, false, ["v2"],
    "static mk_vec_uint8_t mk_fn31(mk_vec_mk_s6 *restrict v0, uint64_t v1, ", ") {"⟩,
  ⟨false, 1382, 1392, .vector, false, ["v6"],
    "    ", ";"⟩,
  ⟨false, 1384, 1392, .vector, false, ["v7"],
    "    ", ";"⟩,
  ⟨false, 1397, 1421, .pair, false, ["v4"],
    "    ", ";"⟩,
  ⟨false, 1399, 1421, .pair, false, ["v5"],
    "    ", ";"⟩,
  ⟨false, 1405, 1417, .pair, false, ["removed"],
    "        ", " = ((*v0)).ptr[at];"⟩,
  ⟨true, 255, 294, .key, false, ["key"],
    "        ", " = {input(&incoming.key)};"⟩,
  ⟨true, 256, 294, .vector, false, ["value"],
    "        ", " = {0};"⟩,
  ⟨true, 280, 294, .value, false, ["old"],
    "        ", " = {0};"⟩,
  ⟨true, 287, 290, .result, false, ["r"],
    "            ", " = mk_fn22(&table, key, value);"⟩]

def spelled (d : Decl) :=
  atLine (if d.driver then harness else measured) d.line [d.text]

set_option maxHeartbeats 2000000 in
theorem declarations (d : Decl) (h : d ∈ decls) : spelled d := by
  simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

structure Use where
  driver : Bool
  line : Nat
  site : Site

def positions (unit : Bool) : Nat → List Edit → List Use
  | _, [] => []
  | line, e :: es =>
    let count := match e with
      | .keep n => n
      | _ => (render [] e).2.length
    let rest := positions unit (line+count) es
    match e with
    | .sample s => ⟨unit, line, s⟩ :: rest
    | _ => rest

def uses := positions false 1 program ++ positions true 1 driver

def binds (u : Use) (d : Decl) : Bool :=
  u.driver == d.driver && d.line < u.line && u.line ≤ d.last &&
    u.site.pointer == d.pointer && u.site.shape == d.shape && d.names.contains u.site.name

theorem order : uses.map Use.site = samples := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bindings : uses.all (fun u => decls.any (binds u)) = true := by decide +kernel

-- v10 in mk_fn24 is a pair, unlike v10 in mk_fn22. The operand
-- spellings at the sample do not distinguish the two declarations.
theorem distinctUses :
    (uses.filter (fun u => u.site.name == "v10")).map
      (fun u => (u.site.id, width u.site.shape)) = [(17,24),(30,48),(34,48)] ∧
    decls.any (binds ⟨false,1190,⟨3,.always,34,false,"v10",.vector⟩⟩) = false := by
  decide +kernel

theorem typed {s : Site} (hit : s ∈ samples) :
    ∃ u ∈ uses, u.site = s ∧ ∃ d ∈ decls, binds u d = true ∧ spelled d := by
  rw [← order] at hit
  obtain ⟨u, seen, rfl⟩ := List.mem_map.mp hit
  obtain ⟨d, known, matchesSite⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp bindings u seen)
  exact ⟨u, seen, rfl, d, known, matchesSite, declarations d known⟩

run_cmd do
  checkNativeProofAxioms ``declarations
  checkNativeProofAxioms ``order
  checkNativeProofAxioms ``bindings
  checkNativeProofAxioms ``distinctUses
  checkNativeProofAxioms ``typed

end NativeProof.LocalCDirect
