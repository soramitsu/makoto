import LocalCSource
import LocalCTransferLog
import LocalCMoveSites

/-!
Concrete syntax and denotation of the two instrumented memory primitives.
The grammar covers the fixed declarations and spelling in the direct table
fixture. The two hex assignments, selected primitive, operands and macro
are computed from typed constructors. The static tokens also include the
checks, casts and sizes around them. Coverage of these productions does
not depend on a projected AST or on the interpreter used in the simulator.
-/
namespace NativeProof.LocalCGrammar
open LocalCSource (File atLine)
open LocalCHex (Index Assignment Body)
open LocalCFrame (Memory Visible Agree)
open LocalCEvaluation (Tree Policy Files Eval Ready Inserts matchesFiles)
open LocalCTransferLog (Clock ValidClock)

def plusIndex (offset : Nat) := if offset = 0 then "" else "+" ++ toString offset

def writeDigit (a : Assignment) : String :=
  let op := match a.select with
    | .shift n => " >> " ++ toString n
    | .mask n => " & " ++ toString n
  "        buf[2*i" ++ plusIndex a.dst ++ "] = alphabet[p[i" ++ plusIndex a.src ++ "]" ++ op ++ "];"

inductive Primitive where
  | copy
  | move
  deriving DecidableEq

def name : Primitive → String
  | .copy => "memcpy"
  | .move => "memmove"

def kind : Primitive → Nat
  | .copy => 0
  | .move => 4

def dispatch (tag : Nat) := if tag = 0 then Primitive.copy else Primitive.move

def allowOverlap (op : Primitive) := op == .move

def choose (yes no : Primitive) :=
  "    void *result = kind == 0 ? " ++ name yes ++ "(dst, src, n) : " ++ name no ++ "(dst, src, n);"

def transferUnit (code : Body) : File := [
  "// Included only in a disposable copy of the generated table functions.",
  "// Record the original bytes before the operation. In particular, reading",
  "// the source after an overlapping memmove can give different bytes.",
  "#include <inttypes.h>",
  "",
  "static FILE *transfer_log;",
  "static size_t transfer_tick, transfer_width;",
  "",
  "static void transfer_hex(const void *data, size_t n) {",
  "    const unsigned char *p = data;",
  "    static const char alphabet[] = \"0123456789abcdef\";",
  "    char buf[2 * sizeof(mk_s6) * MAX_CHAIN + 1];",
  "    CHECK(n <= sizeof(mk_s6) * MAX_CHAIN);",
  "    for (size_t i = 0; i < n; ++i) {",
  writeDigit code.first,
  writeDigit code.second,
  "    }",
  "    buf[2*n] = 0;",
  "    CHECK(fputs(n ? buf : \"-\", transfer_log) >= 0);",
  "}",
  "",
  "static void transfer_open(void) {",
  "    CHECK(!transfer_log && row && row <= ROWS + 1);",
  "    transfer_log = fopen(\"transfer.log\", \"a\");",
  "    CHECK(transfer_log);",
  "}",
  "",
  "static void transfer_close(void) {",
  "    CHECK(fputc('\\n', transfer_log) != EOF);",
  "    CHECK(fclose(transfer_log) == 0);",
  "    transfer_log = NULL;",
  "}",
  "",
  "static void transfer_search(void) {",
  "    transfer_open();",
  "    CHECK(fprintf(transfer_log, \"S %zu %zu\", row, event_count) > 0);",
  "    transfer_close();",
  "}",
  "",
  "static void transfer_begin(unsigned kind, const void *src, size_t n) {",
  "    CHECK(inside && row <= ROWS && src);",
  "    transfer_open();",
  "    transfer_tick = event_count;",
  "    transfer_width = n;",
  "    CHECK(fprintf(transfer_log, \"T %zu %zu %u %\" PRIuPTR \" %zu \",",
  "                  row, transfer_tick, kind, (uintptr_t)src, n) > 0);",
  "    transfer_hex(src, n);",
  "}",
  "",
  "static void transfer_end(const void *dst) {",
  "    CHECK(transfer_log && transfer_tick == event_count && dst);",
  "    CHECK(fprintf(transfer_log, \" %\" PRIuPTR \" \", (uintptr_t)dst) > 0);",
  "    transfer_hex(dst, transfer_width);",
  "    transfer_close();",
  "}",
  "",
  "// Use the operands passed to libc, including one-past pointers on empty moves.",
  "static void *transfer_copy(unsigned kind, void *dst, const void *src, size_t n) {",
  "    transfer_begin(kind, src, n);",
  choose .copy .move,
  "    transfer_end(dst);",
  "    return result;",
  "}",
  "",
  "static void transfer_free(unsigned site, void *p, uint64_t extent, uint64_t alignment) {",
  "    transfer_open();",
  "    CHECK(fprintf(transfer_log, \"F %zu %zu %u %\" PRIuPTR \" %\" PRIu64 \" %\" PRIu64,",
  "                  row, event_count, site, (uintptr_t)p, extent, alignment) > 0);",
  "    transfer_close();",
  "}"]

inductive Site where
  | growth
  | shift
  deriving DecidableEq

def primitive : Site → Primitive
  | .growth => .copy
  | .shift => .move

def arguments : Site → String
  | .growth => "q, p, (size_t)(old_size < new_size ? old_size : new_size)"
  | .shift => "&((*v0)).ptr[at], &((*v0)).ptr[at + 1], (size_t)(((*v0)).len - at - 1) * sizeof(mk_s6)"

def call (site : Site) : String :=
  "        " ++ name (primitive site) ++ "(" ++ arguments site ++ ");"

def expansion (site : Site) : File :=
  let op := primitive site
  let id := name op
  let note := " /* transfer observation */"
  ["#pragma push_macro(\"" ++ id ++ "\")" ++ note,
   "#undef " ++ id ++ note,
   "#define " ++ id ++ "(d,s,n) transfer_copy(" ++ toString (kind op) ++ ", (d), (s), (n))" ++ note,
   call site,
   "#pragma pop_macro(\"" ++ id ++ "\")" ++ note]

def siteAt (plain observed : File) (s : Site) :=
  atLine plain (if s = .growth then 81 else 1340) [call s] ∧
  atLine observed (if s = .growth then 86 else 1408) (expansion s)

theorem selects (s : Site) : dispatch (kind (primitive s)) = primitive s ∧
    kind (primitive s) = (if allowOverlap (primitive s) then 4 else 0) := by
  cases s <;> decide

-- The target of the macro wraps the original primitive. Decoding its
-- kind chooses the branch after all three actual arguments are evaluated.
def operational (b : Body) (site : Site) (c : Clock) (d s n : Nat) :=
  let overlap := allowOverlap (dispatch (kind (primitive site)))
  LocalCMove.instrumented
    (LocalCTransferLog.before (LocalCHex.execute b) c overlap)
    (LocalCTransferLog.after (LocalCHex.execute b) c) d s n overlap

theorem evaluated {v : Visible} {m t : Memory} {f g : Files} {c : Clock}
    {d s n : Nat} (p : Policy) (site : Site)
    (clock : ValidClock c) (valid : LocalCMove.Valid v m d s n (allowOverlap (primitive site)))
    (mem : Agree v m t) (io : matchesFiles f g) :
    let overlap := allowOverlap (primitive site)
    let raw := LocalCMove.original d s n overlap
    let measured := operational LocalCHex.body site c d s n
    let e := LocalCMove.effect m d s n overlap
    let a := LocalCFrame.Action.move d s n overlap
    let final := LocalCFrame.install m a e
    Inserts v raw measured ∧ Ready p measured t g ∧ e.result = .address d ∧
    Eval p raw m f e final f [.access a e] ∧
    ∃ u h, Eval p measured t g e u h [.access a e] ∧ Agree v final u ∧ matchesFiles f h := by
  simp only [operational, (selects site).1]
  exact LocalCTransferLog.transfer (hex := LocalCHex.hex)
    LocalCHex.inserted LocalCHex.safe clock valid mem io

run_cmd do
  checkNativeProofAxioms ``selects
  checkNativeProofAxioms ``evaluated

end NativeProof.LocalCGrammar
