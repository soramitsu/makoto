# A table in C of words for the functions pair_TYPE of word-order.sh, with the
# rank that each has to give, and the loops that compare them. A word is hexadecimal
# text whose order is that of its number: a signed one has its first bit changed.
function flip(s) { return substr("89abcdef01234567", index(DIGITS, substr(s, 1, 1)), 1) substr(s, 2) }
function plain(s) { return "0x" (signed ? flip(s) : s) "u" (length(s) > 8 ? "ll" : "") }
function random(n) { seed = seed * 16807 % 2147483647; return int(seed / 8) % n }
# Few high digits, so that equal and adjacent words are common as well.
function word(    s, i, high) {
    high = random(3) * int(size / 3)
    s = ""
    for (i = 0; i < size; i++) s = s (i < high ? "0" : substr(DIGITS, random(16) + 1, 1))
    return s
}
function rank(a, b, c, d) { if (a == c) { a = b; c = d } return equal + (a "" == c "" ? 0 : a "" < c "" ? -1 : 1) }
function row(a, b, c, d,    r) {
    r = rank("x" a, "x" b, "x" c, "x" d)
    seen[(a == c) r] = 1
    print "{" plain(a) ", " plain(b) ", " plain(c) ", " plain(d) ", " r "}," 
    rows++
}
function type(name, bits, is_signed, equal_rank,    i, j, k, l, a, b, c, d, full) {
    size = bits / 4; signed = is_signed; equal = equal_rank; rows = 0
    split("", seen)
    full = substr("ffffffffffffffff", 1, size)
    limit[1] = substr("0000000000000000", 1, size)
    limit[2] = substr("0000000000000000", 1, size - 1) "1"
    limit[3] = substr("8000000000000000", 1, size)
    limit[4] = "7" substr(full, 2)
    limit[5] = substr(full, 2) "e"
    limit[6] = full
    print "static const uint64_t pair_" name "[][5] = {"
    for (i = 1; i <= 6; i++) for (j = 1; j <= 6; j++) for (k = 1; k <= 6; k++) for (l = 1; l <= 6; l++) row(limit[i], limit[j], limit[k], limit[l])
    for (i = 0; i < 2000; i++) {
        a = word(); b = word(); c = word(); d = word()
        row(a, b, i % 2 ? c : a, i % 8 < 2 ? b : d)
    }
    print "};"
    # Every rank comes from the first words and from the last ones.
    for (i = -1; i <= 1; i++) if (!((1 (equal + i)) in seen) || (i && !((0 (equal + i)) in seen))) exit 1
    main = main "    for (size_t i = 0; i < " rows "; i++) {\n        const uint64_t *w = pair_" name "[i];\n        if ((uint64_t)fn_pair_" name \
        "((uint" bits "_t)w[0], (uint" bits "_t)w[1], (uint" bits "_t)w[2], (uint" bits "_t)w[3]) != w[4]) { printf(\"pair_" name " case %zu\\n\", i); return 1; }\n    }\n" \
        "    puts(\"pair_" name ": " rows " cases\");\n"
}
BEGIN {
    DIGITS = "0123456789abcdef"; seed = 20261231
    print "#include <stdio.h>"
    type("u64", 64, 0, 1); type("i64", 64, 1, 2); type("u32", 32, 0, 1); type("i16", 16, 1, 2); type("u8", 8, 0, 1)
    print "int main(void) {\n" main "    return 0;\n}"
}
