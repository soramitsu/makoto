# Write every Flow operator at every type as a function, in three forms:
#   sweep.flow     the Flow under test
#   reference.mkt  Makoto functions the seed compiles. wide_* follows chapter
#                  01 section 6.1 in 128-bit arithmetic. seed_* uses the
#                  operator itself, where the seed accepts it.
#   table          one row for each Flow function
# Each operator also takes a constant as either operand, and each comparison
# decides a branch in all layouts of the two blocks. The backend has other
# instructions for these.
# Set dir to the output directory.
function wide(a) { return "(" a " as i128)" }

# to is the result type. Without a second operand, second is empty.
function emit(name, op, first, second, to, body, direct,    params, regs, n, i, list) {
    params = "a: " first (second == "" ? "" : ", b: " second)
    printf "fn wide_%s(%s) -> %s { %s }\n", name, params, to, body > mkt
    if (direct != "") printf "fn seed_%s(%s) -> %s { %s }\n", name, params, to, direct > mkt
    if (second == "") {
        flow(name, "", 1, to, first " " to, op " 1 0", 1, first, second, direct)
        if (first == to) flow(name, "_same", 1, to, first, op " 0 0", 0, first, second, direct)
        return
    }
    regs = first " " second
    flow(name, "", 2, to, regs " " to, op " 2 0 1", 2, first, second, direct)
    if (first == to) flow(name, "_first", 2, to, regs, op " 0 0 1", 0, first, second, direct)
    if (second == to) flow(name, "_second", 2, to, regs, op " 1 0 1", 1, first, second, direct)
    if (first == second) flow(name, "_both", 1, to, first " " to, op " 1 0 0", 1, first, first, direct)
    n = split(second == "u32" ? constants[second] " " counts : constants[second], list, " ")
    for (i = 1; i <= n; i++)
        flow(name, "_by" i, 1, to, regs " " to, "const 1 " list[i] "\n" op " 2 0 1", 2, first, second, direct, list[i], "SECOND")
    n = split(constants[first], list, " ")
    for (i = 1; i <= n; i++)
        flow(name, "_of" i, 1, to, second " " first " " to, "const 1 " list[i] "\n" op " 2 1 0", 2, first, second, direct, list[i], "FIRST")
    if (to == "bool" && op != "and" && op != "or" && op != "xor") {
        # The result as a branch only, then also as a value, and a branch
        # on the negated comparison.
        flow(name, "_taken", 2, to, regs " bool bool", op " 2 0 1\nbranch 2 1 2\nblock 1\nconst 3 1\nret 3\nblock 2\nconst 3 0", 3, first, second, direct)
        flow(name, "_fallen", 2, to, regs " bool bool", op " 2 0 1\nbranch 2 2 1\nblock 1\nconst 3 0\nret 3\nblock 2\nconst 3 1", 3, first, second, direct)
        flow(name, "_far", 2, to, regs " bool bool", op " 2 0 1\nbranch 2 2 3\nblock 1\nret 2\nblock 2\nconst 3 1\nret 3\nblock 3\nconst 3 0", 3, first, second, direct)
        flow(name, "_used", 2, to, regs " bool bool", op " 2 0 1\nbranch 2 1 2\nblock 1\nmove 3 2\njump 3\nblock 2\nmove 3 2\njump 3\nblock 3", 3, first, second, direct)
    }
}

# fixed is the constant of the operand that side names.
function flow(name, variant, count, to, regs, text, ret, first, second, direct, fixed, side) {
    printf "func %d %s%s %d %s\nregs %s\nslots -\nblock 0\nat 7\n%s\nret %d\nendfunc\n", id, name, variant, count, to, regs, text, ret > out
    if (variant == "_both") side = "BOTH"
    if (side == "") side = "NEITHER"
    sub(/^-9223372036854775808$/, "-9223372036854775807-1", fixed)
    if (fixed == "") fixed = 0
    printf "%s %s %s %d %s %s%s %s\n", name, toupper(first), (second == "" ? "NONE" : toupper(second)), (direct != ""), side, fixed, (fixed ~ /^[0-9]/ ? "u" : ""), variant > table
    id++
}

function integers(t, bits, sign,    x, y, p, small) {
    x = wide("a"); y = wide("b")
    # The seed has no wrapping operators and shifts on i8 and i16, and no
    # bit operations on signed types.
    small = sign && bits < 32
    emit("add_" t, "add", t, t, t, "(" x " + " y ") as " t, "a + b")
    emit("sub_" t, "sub", t, t, t, "(" x " - " y ") as " t, "a - b")
    emit("mul_" t, "mul", t, t, t, "(" x " * " y ") as " t, "a * b")
    emit("addw_" t, "addw", t, t, t, "(" x " + " y ") as% " t, small ? "" : "a +% b")
    emit("subw_" t, "subw", t, t, t, "(" x " - " y ") as% " t, small ? "" : "a -% b")
    emit("mulw_" t, "mulw", t, t, t, "(" x " *% " y ") as% " t, small ? "" : "a *% b")
    emit("div_" t, "div", t, t, t, "(" x " / " y ") as " t, "a / b")
    emit("rem_" t, "rem", t, t, t, "let q = (" x " / " y ") as " t "; (" x " - (q as i128) * " y ") as " t, "a % b")
    p = " as% u128)"
    emit("and_" t, "and", t, t, t, "((" x p " & (" y p ") as% " t, sign ? "" : "a & b")
    emit("or_" t, "or", t, t, t, "((" x p " | (" y p ") as% " t, sign ? "" : "a | b")
    emit("xor_" t, "xor", t, t, t, "((" x p " ^ (" y p ") as% " t, sign ? "" : "a ^ b")
    p = "assert b < " bits "; let p = 1i128 << b; let x = a as i128; "
    emit("shl_" t, "shl", t, "u32", t, p "(x * p) as " t, small ? "" : "a << b")
    emit("shlw_" t, "shlw", t, "u32", t, p "(x *% p) as% " t, small ? "" : "a <<% b")
    # The floor of the quotient, from a truncating division.
    emit("shr_" t, "shr", t, "u32", t, p "if x >= 0 { return (x / p) as " t "; } (0 - (p - 1 - x) / p) as " t, small ? "" : "a >> b")
    if (sign) emit("neg_" t, "neg", t, "", t, "(0 - " x ") as " t, "-a")
    emit("not_" t, "not", t, "", t, "(-1i128 - " x ") as% " t, sign ? "" : "!a")
    emit("eq_" t, "eq", t, t, "bool", x " - " y " == 0", "a == b")
    emit("ne_" t, "ne", t, t, "bool", x " - " y " != 0", "a != b")
    emit("lt_" t, "lt", t, t, "bool", x " - " y " < 0", "a < b")
    emit("le_" t, "le", t, t, "bool", x " - " y " <= 0", "a <= b")
    emit("gt_" t, "gt", t, t, "bool", x " - " y " > 0", "a > b")
    emit("ge_" t, "ge", t, t, "bool", x " - " y " >= 0", "a >= b")
    for (p = 1; p <= 8; p++) {
        emit("cast_" t "_" types[p], "cast", t, "", types[p], x " as " types[p], "a as " types[p])
        emit("castw_" t "_" types[p], "castw", t, "", types[p], x " as% " types[p], "a as% " types[p])
    }
    emit("move_" t, "move", t, "", t, "a", "")
    # The seed does not convert bool.
    emit("cast_bool_" t, "cast", "bool", "", t, "if a { 1 } else { 0 }", "")
    emit("castw_bool_" t, "castw", "bool", "", t, "if a { 1 } else { 0 }", "")
}

BEGIN {
    mkt = dir "/reference.mkt"; out = dir "/sweep.flow"; table = dir "/table"
    print "flow 2" > out
    split("u8 u16 u32 u64 i8 i16 i32 i64", types, " ")
    # Powers of two, masks, both limits, and the largest immediate operand.
    constants["bool"] = "0 1"
    constants["u8"] = "0 1 2 3 10 127 128 255"
    constants["u16"] = "0 1 2 7 255 256 4095 4096 32768 65535"
    constants["u32"] = "0 1 2 1000 4095 4096 65535 2147483648 4294967295"
    constants["u64"] = "0 1 2 1000 4095 4096 4294967295 4611686018427387904 9223372036854775808 18446744073709551615"
    constants["i8"] = "0 1 2 3 10 127 -1 -2 -128"
    constants["i16"] = "0 1 2 7 255 256 4095 4096 32767 -1 -2 -255 -32768"
    constants["i32"] = "0 1 2 1000 4095 4096 65535 2147483647 -1 -2 -4095 -2147483648"
    constants["i64"] = "0 1 2 1000 4095 4096 4294967295 4611686018427387904 9223372036854775807 -1 -2 -4096 -4294967296 -9223372036854775808"
    # Shift counts around every width.
    counts = "7 8 9 15 16 17 31 32 33 63 64 65"
    for (i = 1; i <= 8; i++) integers(types[i], substr(types[i], 2) + 0, substr(types[i], 1, 1) == "i")
    # The seed has the logical operators for bool instead of & and |.
    emit("and_bool", "and", "bool", "bool", "bool", "if a { b } else { false }", "a && b")
    emit("or_bool", "or", "bool", "bool", "bool", "if a { true } else { b }", "a || b")
    emit("xor_bool", "xor", "bool", "bool", "bool", "if a { !b } else { b }", "")
    emit("eq_bool", "eq", "bool", "bool", "bool", "if a { b } else { !b }", "a == b")
    emit("ne_bool", "ne", "bool", "bool", "bool", "if a { !b } else { b }", "a != b")
    emit("not_bool", "not", "bool", "", "bool", "if a { false } else { true }", "!a")
    emit("move_bool", "move", "bool", "", "bool", "a", "")
    print "fn main() {}" > mkt
    printf "func %d main 0 void\nregs -\nslots -\nblock 0\nret -\nendfunc\nentry %d\nend\n", id, id > out
}
