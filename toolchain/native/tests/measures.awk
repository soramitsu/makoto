# Write one third of the functions of the measure sweep.
#   measures.mkt  each has one loop, whose measure is the form under test.
#                 The loop runs once for every set of arguments after the
#                 first, so that every set gives the measure a new value.
#   table         one row for each function: id, types and sets of arguments
# Set dir to the output directory and part to 0, 1 or 2.
function emit(form, a, b, c,    id, rest, i, params, body, names, types, rounds) {
    id = total++
    if (id % 3 != part) return
    id = kept++
    # Six arguments: three sets of two values, or two sets of three.
    rest = (c == "") ? 2 : 3
    rounds = 6 / rest - 1
    split("a b c", names, " ")
    types[1] = a; types[2] = b; types[3] = c
    for (i = 0; i < 6; i++) params = params (i ? ", " : "") names[i % rest + 1] int(i / rest) ": " types[i % rest + 1]
    for (i = 1; i <= rest; i++) body = body "let mut " names[i] " = " names[i] "0; "
    body = body "let mut k = 0u8; while k < " rounds " decreases " form " { "
    if (rounds == 1) body = body "a = a1; b = b1; c = c1; "
    else body = body "if k == 0 { a = a1; b = b1; } else { a = a2; b = b2; } "
    printf "fn p%d(%s) -> u8 { %sk += 1; } k }\n", id, params, body > (dir "/measures.mkt")
    printf "{\"%s\", {%s, %s, %s}, %d, s%d},\n", form, toupper(a), toupper(b), (c == "" ? "NONE" : toupper(c)), rest, id > (dir "/table")
}
BEGIN {
    all = split("u8 u16 u32 u64 usize i8 i16 i32 i64", T, " ")
    few = split("u8 u32 u64 i32 i64", F, " ")
    three = split("u8 u64 i64", W, " ")
    most = "18446744073709551615u64"
    # A cast faults if the value does not fit.
    for (i = 1; i <= all; i++) for (j = 1; j <= all; j++) emit("a as " T[j] (T[j] ~ /^i/ ? " - 0" : ""), T[i], T[i], "")
    for (i = 1; i <= all; i++) for (j = 1; j <= all; j++) {
        emit("a - b", T[i], T[j], "")
        emit("a + b", T[i], T[j], "")
        emit("a * b", T[i], T[j], "")
    }
    n = split("4 * a + 1 - b|a + " most " - b|(a - b) * " most "|9223372036854775808u64 - a|(a + b) * (a - b)|(b - a) * (b - a)|a * b * a|a * a * a * b * b - a|a * a * a * a - b", P, "|")
    for (i = 1; i <= few; i++) for (j = 1; j <= few; j++) for (k = 1; k <= n; k++) emit(P[k], F[i], F[j], "")
    n = split("a - b - c|a - (b + c)|a + b - c|a * b - c|a - b * c|(a - b) * c|(a - b) * (b - c)|a * b * c|a * b + b * c", P, "|")
    for (i = 1; i <= three; i++) for (j = 1; j <= three; j++) for (l = 1; l <= three; l++)
        for (k = 1; k <= n; k++) emit(P[k], W[i], W[j], W[l])
    print "fn main() {}" > (dir "/measures.mkt")
}
