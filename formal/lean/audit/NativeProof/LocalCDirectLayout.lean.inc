import LocalCDirectSplice

/-!
Ask the target C compiler to check the ABI assumptions independently.
Place the assertions in the same lexical scope as each operand. The
result is a separate qualification check. No compiler response enters
the proof of the operational theorems.
-/
namespace NativeProof.LocalCDirect
open LocalCSource (File)
open LocalCSplice LocalCSample

def cType : Shape → String
  | .key => "mk_s5"
  | .pair => "mk_s6"
  | _ => "mk_vec_uint8_t"

def typeCheck (s : LocalCSample.Site) : String :=
  "    _Static_assert(_Generic(&(" ++ arg s ++ "), " ++ cType s.shape ++
    " *: 1, default: 0) && sizeof(" ++ arg s ++ ") == " ++ toString (width s.shape) ++
    ", \"local sample " ++ toString s.id ++ "\");"

def abiChecks : File := [
  "_Static_assert(CHAR_BIT == 8 && sizeof(int) == 4 && sizeof(size_t) == 8, \"scalars\");",
  "_Static_assert(sizeof(void *) == 8 && sizeof(uintptr_t) == 8, \"pointers\");",
  "_Static_assert('0' == 48 && '9' == 57 && 'a' == 97 && 'f' == 102, \"hex characters\");",
  "_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, \"word order\");",
  "_Static_assert(sizeof(mk_s5) == 24 && sizeof(mk_s6) == 48 && offsetof(mk_s6, f1) == 24, \"pair\");",
  "_Static_assert(offsetof(mk_opt_mk_vec_uint8_t, value) == 8, \"option\");",
  "_Static_assert(offsetof(mk_e8, u.v0.f0.value) == 16, \"value\");",
  "_Static_assert(_Alignof(mk_s6) == 8 && _Alignof(mk_vec_uint8_t) == 8, \"alignment\");"]

def ownerChecks : File := [
  "_Static_assert(sizeof(Entry) == 16 && sizeof(Chain) == 152, \"chain stride\");",
  "_Static_assert(offsetof(Chain, len) == 8 && offsetof(Chain, cap) == 16, \"chain fields\");",
  "_Static_assert(sizeof(owners) == 4 * 152 && _Alignof(Chain) == 8, \"owners\");",
  "_Static_assert(sizeof(mk_vec_mk_s6) == 24 && offsetof(mk_vec_mk_s6, ptr) == 0, \"bucket\");",
  "_Static_assert(offsetof(mk_vec_mk_s6, len) == 8 && offsetof(mk_vec_mk_s6, cap) == 16, \"bucket fields\");",
  "_Static_assert(offsetof(mk_s6, f0) == 0 && offsetof(mk_s5, f0) == 0, \"key\");",
  "_Static_assert(offsetof(mk_vec_uint8_t, ptr) == 0 && offsetof(mk_vec_uint8_t, len) == 8 && offsetof(mk_vec_uint8_t, cap) == 16, \"key fields\");",
  "_Static_assert(MAX_CHAIN == 8 && MAX_BYTES == 8, \"lookup bounds\");"]

def annotate : List Edit → File → File
  | [], _ => []
  | e :: es, input =>
    let extra := match e with
      | .sample s => [typeCheck s]
      | _ => []
    extra ++ (render input e).2 ++ annotate es (input.drop (consume e))

run_cmd do
  let write := fun (path : String) (lines : File) =>
    IO.FS.writeFile path (String.intercalate "\n" lines ++ "\n")
  write "layouts/process.c" (annotate program raw ++ abiChecks)
  write "layouts/table_cases.c" (annotate driver table ++ ownerChecks)

end NativeProof.LocalCDirect
