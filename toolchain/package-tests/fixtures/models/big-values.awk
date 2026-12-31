# Write the program of big-values.sh to the file `source` and its output to
# `expected`. The files are those of big.bc with w=0, of bits.awk after bc,
# and of big.bc with w=2. `n` is the number of bits.
BEGIN { k = 0 }
FILENAME != last { last = FILENAME; file++ }
file == 1 { value[count++] = $1 }
file == 2 { bits[given++] = $1 }
file == 3 { known[lines++] = $1 }
function result(text, x) {
    print x > expected
    # Every operator, and a rotating choice of operands, is a constant too.
    if ((row++ + i) % 9 == 0) { constants = constants "const R" k ": BigInt = " text ";\n"; prints = prints "    show(R" k++ ");\n"; folded = folded x "\n" }
}
END {
    split("0 1 63 64 65", shift, " "); shift[6] = n - 1; shift[7] = n; shift[8] = n + 1
    for (i = 0; i < count; i++) {
        row = 0
        for (j = 0; j < count; j++) {
            pair = "V" i " %s V" j
            result(sprintf(pair, "+"), known[at++]); result(sprintf(pair, "-"), known[at++]); result(sprintf(pair, "*"), known[at++])
            result(sprintf(pair, "&"), bits[of++]); result(sprintf(pair, "|"), bits[of++]); result(sprintf(pair, "^"), bits[of++])
            if (value[j] != "0") { result("V" i " / V" j, known[at++]); result("V" i " % V" j, known[at++]) }
        }
        for (j = 1; j <= 8; j++) { result("V" i " << " shift[j], known[at++]); result("V" i " >> " shift[j], known[at++]) }
        result("!V" i, known[at++]); result("-V" i, known[at++])
        order = ""
        for (j = 0; j < count; j++) order = order sprintf("%03d", known[at++])
        print order > expected
    }
    if (at != lines || of != given) { print "big-values.awk: " lines " and " given " results for " at " and " of > "/dev/stderr"; exit 1 }
    printf "%s", folded > expected
    for (i = 0; i < count; i++) { printf "const V%d: BigInt = %s;\n", i, value[i] > source; list = list (i ? ", " : "") "V" i }
    printf "%s", constants > source
    print "fn show(x: BigInt) uses io { print_bigint(x); println(); }" > source
    print "fn bit(b: bool) uses io { print_uint(if b { 1 } else { 0 }); }" > source
    split("add + sub - mul * and & or | xor ^", op, " ")
    for (j = 1; j < 12; j += 2) printf "fn %s(x: BigInt, y: BigInt) -> BigInt ensures result == x %s y { x %s y }\n", op[j], op[j + 1], op[j + 1] > source
    split("shl << shr >>", op, " ")
    for (j = 1; j < 4; j += 2) printf "fn %s(x: BigInt, k: u32) -> BigInt ensures result == x %s k { x %s k }\n", op[j], op[j + 1], op[j + 1] > source
    split("not ! negate -", op, " ")
    for (j = 1; j < 4; j += 2) printf "fn %s(x: BigInt) -> BigInt ensures result == %sx { %sx }\n", op[j], op[j + 1], op[j + 1] > source
    print "fn quotient(x: BigInt, y: BigInt) -> BigInt requires y != 0\n    ensures result * y + (x - result * y) == x\n    ensures x >= 0 && y > 0 ==> result == x / y { x / y }" > source
    print "fn left(x: BigUint, y: BigUint) -> BigUint requires y > 0 ensures result == x % y { x % y }" > source
    print "fn rest(x: BigInt, y: BigInt) -> BigInt requires y != 0\n    ensures x >= 0 && y > 0 ==> 0 <= result && result < y {\n    if x >= 0 && y > 0 { return left(x as BigUint, y as BigUint) as BigInt; }\n    x % y\n}" > source
    print "fn main() uses io {\n    let v = [" list "];" > source
    printf "    let counts = [" > source
    for (j = 1; j <= 8; j++) printf "%s%du32", (j > 1 ? ", " : ""), shift[j] > source
    print "];\n    for i in 0..v.len() {\n        for j in 0..v.len() {" > source
    print "            show(add(v[i], v[j])); show(sub(v[i], v[j])); show(mul(v[i], v[j]));" > source
    print "            show(and(v[i], v[j])); show(or(v[i], v[j])); show(xor(v[i], v[j]));" > source
    print "            if v[j] != 0 { show(quotient(v[i], v[j])); show(rest(v[i], v[j])); }\n        }" > source
    print "        for j in 0..counts.len() { show(shl(v[i], counts[j])); show(shr(v[i], counts[j])); }" > source
    print "        show(not(v[i]));\n        show(negate(v[i]));" > source
    print "        for j in 0..v.len() { bit(v[i] < v[j]); bit(v[i] == v[j]); bit(v[i] <= v[j]); }\n        println();\n    }" > source
    print prints "}" > source
}
