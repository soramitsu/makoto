# The modules of the guarded lookup in the order of their use, for the
# scripts of this directory. They have no blanks in their names.
STD="binary64 byte_index byte_writer bytes decimal directory float_shortest fs hex json json_filter json_object json_string json_text json_value little_endian path sha256 statistics unicode utf8"
MODULES="toolchain/base/diag"
add() { prefix=$1; shift; for name do MODULES="$MODULES toolchain/$prefix$name"; done; }
add syntax/syn_ ast check codes lex parse unicode
add core/ wire declarations execution specs
add image/ image core_ids core_types
add validate/val_ print diag types spec flow profile body records graph items asm
add interp/int_ big heap types code eval sched body world state builtin exec run admit
add certify/cert_ text value number json digest names
add learn/lookup/ stride
add learn/big/ domain
add learn/evaluate_command/leval_ types json pure
add learn/package/lpkg_ options body
add learn/benchmark_command/lbench_ cases
add learn/lookup_command/llook_ keys signature fit probe keys_tests
