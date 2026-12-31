# Translate Flow 2 to C, as a second reading of it that shares nothing with
# the ARM64 backend. Tests use it to tell errors of the lowering from errors
# of the backend, and link its output with runtime/runtime.c. It checks
# the form of a program, but not that registers are initialized.
#   awk -f flow.awk < PROGRAM.flow > PROGRAM.c
function bad(why) { print "flow.awk: line " NR ": " why > "/dev/stderr"; failed = 1; exit 1 }
function need(good, why) { if (!good) bad(why ": " $0) }
function number(x) { return x ~ /^(0|[1-9][0-9]*)$/ }
function reg(x) { if (!number(x) || !(x in type)) bad("no register " x ": " $0); return "r" x }
function typed(x, t) { reg(x); if (type[x] != t) bad("register " x " is not " t ": " $0); return "r" x }
function whole(t) { return t ~ /^[ui](8|16|32|64)$/ }
function integer(x) { reg(x); if (!whole(type[x])) bad("register " x " is no integer: " $0); return "r" x }
function same(a, b) { if (type[a] != type[b]) bad("types differ: " $0) }
function set(d, t, value) { print "  " typed(d, t) " = " value ";" }
function fault(condition, class) { need(at != "", "no position"); print "  if (" condition ") mk_fault(" class ", " at ");" }
function target(x) { need(number(x) && x > 0, "bad target"); wanted[x] = 1; return "b" x }
function size(x, low) { need(number(x) && x >= low && x < 2147483648, "bad size"); return x }
BEGIN {
    n = split("bounds overflow div_zero shift unreachable variant precondition postcondition invariant termination assertion", names, " ")
    for (i = 1; i <= n; i++) class[names[i]] = i
    n = split("bool u8 u16 u32 u64 i8 i16 i32 i64 ptr", names, " ")
    split("_Bool uint8_t uint16_t uint32_t uint64_t int8_t int16_t int32_t int64_t p", ctypes, " ")
    for (i = 1; i <= n; i++) C[names[i]] = ctypes[i]
    # Parameters of the runtime functions, after the result.
    split("print_int:-:i64 print_uint:-:u64 print_bool:-:bool println:- print_bytes:-:ptr:u64 eprint_bytes:-:ptr:u64 read_byte:i64 realloc:ptr:ptr:u64 free:-:ptr memcpy:-:ptr:ptr:u64 memmove:-:ptr:ptr:u64", list, " ")
    for (i in list) { split(list[i], one, ":"); runtime[one[1]] = list[i] }
    split("add sub mul", list, " "); split("+ - *", signs, " ")
    for (i in list) { checked[list[i]] = 1; wrapping[list[i] "w"] = signs[i] }
    split("eq ne lt le gt ge", list, " "); split("== != < <= > >=", signs, " ")
    for (i in list) compare[list[i]] = signs[i]
    split("and or xor", list, " "); split("& | ^", signs, " ")
    for (i in list) bits[list[i]] = signs[i]
    print "#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\n#include \"runtime.h\"\ntypedef uint8_t *p;"
    getline; need($0 == "flow 2", "not Flow 2")
    part = "data"
}
part == "data" && $1 == "data" {
    need(NF == 3 && $2 == datas + 0 && ($3 == "-" || ($3 ~ /^[0-9a-f]+$/ && length($3) % 2 == 0)), "bad data")
    text = ""; long = $3 == "-" ? 0 : length($3) / 2
    for (i = 0; i < long; i++) text = text "0x" substr($3, 2 * i + 1, 2) ","
    print "static const uint8_t d" $2 "[] = {" text "0};"
    length_of[datas++] = long; next
}
(part == "data" || part == "global") && $1 == "global" {
    part = "global"
    need(NF == 3 && $2 == globals + 0 && $3 >= 1, "bad global"); size($3, 1)
    print "static _Alignas(16) uint8_t g" $2 "[" $3 "];"
    global_size[globals++] = $3; next
}
(part == "data" || part == "global" || part == "func") && $1 == "func" {
    need(NF == 5 && $2 == funcs + 0 && $3 ~ /^[A-Za-z_][A-Za-z0-9_]*$/ && $4 <= 64 && ($5 == "void" || $5 in C), "bad function")
    id = funcs++; params = $4; result = $5; label = $3
    result_of[id] = result; count_of[id] = params
    split("", type); split("", slot); split("", wanted); split("", seen)
    getline; need($1 == "regs" && NF >= 2, "no registers")
    registers = 0
    if ($2 != "-") for (i = 2; i <= NF; i++) { need($i in C, "bad type"); type[registers++] = $i }
    need(params <= registers, "too few registers")
    signature = "static " (result == "void" ? "void" : C[result]) " f" id "("
    kinds = ""
    for (i = 0; i < params; i++) { signature = signature (i ? ", " : "") C[type[i]] " r" i; kinds = kinds " " type[i] }
    kinds_of[id] = kinds
    signature = signature (params ? ")" : "void)")
    heads[id] = signature ";"
    body = 1
    getline; need($1 == "slots" && NF >= 2, "no slots")
    print "// " label "\nHEAD " id
    print signature " {"
    for (i = params; i < registers; i++) print "  " C[type[i]] " r" i ";"
    slots = 0
    if ($2 != "-") for (i = 2; i <= NF; i++) { size($i, 1); print "  _Alignas(16) uint8_t s" slots "[" $i "];"; slot[slots++] = $i }
    blocks = 0; open = 0; part = "body"; next
}
part == "body" && $1 == "endfunc" {
    need(!open && blocks > 0 && NF == 1, "open block")
    for (i in wanted) need(i in seen, "no block " i)
    print "}"; part = "func"; next
}
part == "func" && $1 == "entry" {
    need(NF == 2 && $2 in result_of, "bad entry")
    need(count_of[$2] == 0 && (result_of[$2] == "void" || result_of[$2] == "u8"), "bad entry type")
    for (i in called) { split(called[i], c, "|"); need(c[1] in result_of && kinds_of[c[1]] == c[2] && result_of[c[1]] == c[3], "bad call in line " i) }
    print "uint32_t mk_entry(void) { " (result_of[$2] == "void" ? "f" $2 "(); return 0;" : "return f" $2 "();") " }"
    getline; need($0 == "end", "no end")
    if (getline > 0) bad("text after the end")
    done = 1; exit
}
part != "body" { bad("unexpected: " $0) }
$1 == "block" {
    need(!open && NF == 2 && $2 == blocks + 0, "bad block"); seen[blocks++] = 1
    open = 1; at = ""; print ($2 ? "b" $2 ":;" : ""); next
}
!open { bad("outside a block: " $0) }
$1 == "at" { need(NF == 2 && number($2), "bad position"); at = $2; next }
$1 == "const" {
    need(NF == 3 && $3 ~ /^(0|-?[1-9][0-9]*)$/, "bad constant"); t = type[$2]; reg($2)
    if (t == "ptr") { need($3 == "0", "bad pointer"); set($2, t, "0") }
    else if (t == "bool") { need($3 ~ /^[01]$/, "bad bool"); set($2, t, $3) }
    else if ($3 == "-9223372036854775808") set($2, "i64", "INT64_MIN")
    else { need(t ~ /^i/ || $3 !~ /^-/, "sign"); print "  _Static_assert((" C[t] ")" $3 (t ~ /^u/ ? "u" : "") "ll == " $3 (t ~ /^u/ ? "u" : "") "ll, \"range\");"; set($2, t, $3 (t ~ /^u/ ? "ull" : "ll")) }
    next
}
$1 == "move" { need(NF == 3, "form"); reg($2); set($2, type[$2], typed($3, type[$2])); next }
$1 in checked || $1 in wrapping || $1 == "div" || $1 == "rem" {
    need(NF == 4, "form"); integer($2); same($2, $3); same($2, $4); t = type[$2]; a = reg($3); b = reg($4)
    if ($1 in checked) { print "  { " C[t] " x;"; fault("__builtin_" $1 "_overflow(" a ", " b ", &x)", class["overflow"]); set($2, t, "x"); print "  }" }
    else if ($1 in wrapping) set($2, t, "(" C[t] ")((uint64_t)" a " " wrapping[$1] " (uint64_t)" b ")")
    else {
        fault(b " == 0", class["div_zero"])
        if (t ~ /^i/) { w = substr(t, 2); fault(b " == -1 && " a " == INT" w "_MIN", class["overflow"]) }
        set($2, t, "(" C[t] ")(" a ($1 == "div" ? " / " : " % ") b ")")
    }
    next
}
$1 in bits { need(NF == 4 && (type[$2] == "bool" || whole(type[$2])), "form"); same($2, $3); same($2, $4); set($2, type[$2], "(" C[type[$2]] ")(" reg($3) " " bits[$1] " " reg($4) ")"); next }
$1 == "shl" || $1 == "shr" || $1 == "shlw" {
    need(NF == 4, "form"); integer($2); same($2, $3); t = type[$2]; w = substr(t, 2); a = reg($3); b = typed($4, "u32")
    fault(b " >= " w, class["shift"])
    if ($1 == "shr") set($2, t, "(" C[t] ")(" a " >> " b ")")
    else {
        if ($1 == "shl") fault("(" C[t] ")((" C[t] ")((uint64_t)" a " << " b ") >> " b ") != " a, class["overflow"])
        set($2, t, "(" C[t] ")((uint64_t)" a " << " b ")")
    }
    next
}
$1 == "neg" { need(NF == 3 && type[$2] ~ /^i/, "form"); same($2, $3); t = type[$2]; fault(reg($3) " == INT" substr(t, 2) "_MIN", class["overflow"]); set($2, t, "(" C[t] ")-" reg($3)); next }
$1 == "not" { need(NF == 3 && (type[$2] == "bool" || whole(type[$2])), "form"); same($2, $3); set($2, type[$2], (type[$2] == "bool" ? "!" : "(" C[type[$2]] ")~") reg($3)); next }
$1 in compare {
    need(NF == 4 && (whole(type[$3]) || $1 == "eq" || $1 == "ne"), "form"); same($3, $4)
    set($2, "bool", reg($3) " " compare[$1] " " reg($4)); next
}
$1 == "cast" || $1 == "castw" {
    need(NF == 3, "form"); integer($2); t = type[$2]; from = type[$3]; a = reg($3); need(from == "bool" || whole(from), "form")
    if ($1 == "cast" && from != "bool") {
        need(at != "", "no position")
        fault("__builtin_add_overflow(" a ", 0, &(" C[t] "){0})", class["overflow"])
    }
    set($2, t, "(" C[t] ")" a); next
}
$1 == "addr" {
    need(NF == 5 && number($5), "form")
    if ($3 == "slot") { need($4 in slot && $5 <= slot[$4], "no slot"); set($2, "ptr", "s" $4 " + " $5) }
    else if ($3 == "global") { need($4 in global_size && $5 <= global_size[$4], "no global"); set($2, "ptr", "g" $4 " + " $5) }
    else { need($3 == "data" && $4 in length_of && $5 <= length_of[$4], "no data"); set($2, "ptr", "(p)d" $4 " + " $5) }
    next
}
$1 == "offset" { need(NF == 4, "form"); set($2, "ptr", typed($3, "ptr") " + " size($4, 0)); next }
$1 == "index" { need(NF == 5, "form"); set($2, "ptr", typed($3, "ptr") " + " typed($4, "u64") " * " size($5, 1) "u"); next }
$1 == "load" { need(NF == 4, "form"); reg($2); print "  memcpy(&" reg($2) ", " typed($3, "ptr") " + " size($4, 0) ", " "sizeof " reg($2) ");"; next }
$1 == "store" { need(NF == 4, "form"); print "  memcpy(" typed($2, "ptr") " + " size($3, 0) ", &" reg($4) ", sizeof " reg($4) ");"; next }
$1 == "zero" { need(NF == 3, "form"); print "  memset(" typed($2, "ptr") ", 0, " size($3, 1) ");"; next }
$1 == "copy" { need(NF == 4, "form"); print "  memmove(" typed($2, "ptr") ", " typed($3, "ptr") ", " size($4, 1) ");"; next }
$1 == "bounds" { need(NF == 3, "form"); fault(typed($2, "u64") " >= " typed($3, "u64"), class["bounds"]); next }
$1 == "check" { need(NF == 3 && $3 in class, "form"); fault("!" typed($2, "bool"), class[$3]); next }
$1 == "call" {
    need(NF >= 3 && number($3), "form"); text = ""; kinds = ""
    for (i = 4; i <= NF; i++) { text = text (i > 4 ? ", " : "") reg($i); kinds = kinds " " type[$i] }
    called[NR] = $3 "|" kinds "|" ($2 == "-" ? "void" : type[$2])
    text = "f" $3 "(" text ")"
    if ($2 == "-") print "  " text ";"; else print "  " reg($2) " = " text ";"
    next
}
$1 == "rt" {
    need($3 in runtime, "no such function"); k = split(runtime[$3], one, ":"); need(NF == k + 1, "arguments")
    text = ""
    for (i = 3; i <= k; i++) text = text (i > 3 ? ", " : "") typed($(i + 1), one[i])
    text = ($3 ~ /^(realloc|free|memcpy|memmove)$/ ? "" : "mk_") $3 "(" text ")"
    if (one[2] == "-") { need($2 == "-", "no result"); print "  " text ";" } else set($2, one[2], text)
    next
}
$1 == "str" { need(NF == 2 && $2 in length_of, "form"); print "  mk_print_bytes(d" $2 ", " length_of[$2] ");"; next }
$1 == "jump" { need(NF == 2, "form"); print "  goto " target($2) ";"; open = 0; next }
$1 == "branch" { need(NF == 4, "form"); print "  if (" typed($2, "bool") ") goto " target($3) "; else goto " target($4) ";"; open = 0; next }
$1 == "ret" { need(NF == 2 && ($2 == "-") == (result == "void"), "form"); print "  return" ($2 == "-" ? "" : " " typed($2, result)) ";"; open = 0; next }
$1 == "trap" { need(NF == 2 && $2 in class && at != "", "form"); print "  mk_fault(" class[$2] ", " at ");"; open = 0; next }
{ bad("unknown: " $0) }
END { if (!failed && !done) { print "flow.awk: the program ends early" > "/dev/stderr"; exit 1 } }
