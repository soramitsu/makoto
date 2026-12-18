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

-- Additional objects touched before lookup_begin. Block and ArenaEvent
-- have padding on this target. These checks locate their fields without
-- assigning a value to any padding or to the representation of null.
def inputChecks : File := [
  "_Static_assert(ROWS == 35 && LIMIT == 80, \"input limits\");",
  "_Static_assert(sizeof(uint64_t) == 8 && sizeof(uint8_t *) == 8 && sizeof(mk_s6 *) == 8, \"input widths\");",
  "_Static_assert(_Alignof(size_t) == 8 && _Alignof(void *) == 8 && _Alignof(int) == 4, \"input alignment\");",
  "_Static_assert(sizeof(mk_a4_mk_vec_mk_s6) == 96 && _Alignof(mk_a4_mk_vec_mk_s6) == 8, \"bucket array\");",
  "_Static_assert(offsetof(mk_a4_mk_vec_mk_s6, data) == 0 && sizeof(((mk_a4_mk_vec_mk_s6 *)0)->data) == 96, \"bucket positions\");",
  "_Static_assert(sizeof(mk_s4) == 96 && _Alignof(mk_s4) == 8 && offsetof(mk_s4, f0) == 0, \"empty table\");",
  "_Static_assert(_Alignof(mk_vec_mk_s6) == 8 && _Alignof(mk_s5) == 8 && sizeof(mk_vec_uint8_t) == 24, \"input vectors\");",
  "_Static_assert(_Alignof(Entry) == 8 && offsetof(Entry, key) == 0 && offsetof(Entry, value) == 8, \"incoming ids\");",
  "_Static_assert(offsetof(Chain, id) == 0 && offsetof(Chain, entries) == 24, \"initial owners\");",
  "_Static_assert(sizeof(Block) == 40 && _Alignof(Block) == 8 && sizeof(blocks) == 80 * 40, \"input registry\");",
  "_Static_assert(offsetof(Block, ptr) == 0 && offsetof(Block, size) == 8 && offsetof(Block, id) == 16, \"registry fields\");",
  "_Static_assert(offsetof(Block, original) == 24 && sizeof(blocks[0].original) == 8 && offsetof(Block, claimed) == 32, \"input bytes\");",
  "_Static_assert(sizeof(ArenaEvent) == 32 && _Alignof(ArenaEvent) == 8 && sizeof(events) == 80 * 32, \"event array\");",
  "_Static_assert(offsetof(ArenaEvent, op) == 0 && offsetof(ArenaEvent, id) == 8, \"event identity\");",
  "_Static_assert(offsetof(ArenaEvent, address) == 16 && offsetof(ArenaEvent, size) == 24, \"event payload\");",
  "_Static_assert(sizeof(Drop) == 16 && _Alignof(Drop) == 8 && sizeof(drops) == 80 * 16, \"drop array\");",
  "_Static_assert(offsetof(Drop, id) == 0 && offsetof(Drop, during_call) == 8 && offsetof(Drop, payload) == 12, \"drop fields\");",
  "_Static_assert(sizeof(live) == 8 && sizeof(serial) == 8 && sizeof(event_count) == 8 && sizeof(ndrops) == 8, \"input counters\");",
  "_Static_assert(sizeof(row) == 8 && sizeof(refused_at) == 8 && sizeof(inside) == 4 && 'A' == 65, \"input controls\");"]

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
  write "layouts/table_cases.c" (annotate driver table ++ ownerChecks ++ inputChecks)

end NativeProof.LocalCDirect
