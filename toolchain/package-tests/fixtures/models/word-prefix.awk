# A table in C of words for the functions key0 to key8 of word-order.sh, with
# the answer for each flag, and the loops that compare them. A key is
# hexadecimal text.
function random(n) { seed = seed * 16807 % 2147483647; return int(seed / 8) % n }
function row(word,    f, r, s) {
    s = "{0x" word "ull"
    for (f = 1; f <= 4; f++) { r = (flag[f] == 0 || "x" word == "x" key) ? 1 : 0; s = s ", " r; if (!r) no = 1; if (rows == 1 && !r) missed = 1 }
    print s "},"
    rows++
}
# One bit of a digit, from the highest, changed.
function changed(digit, bit,    v, w) { v = index(DIGITS, digit) - 1; w = 8 / 2 ^ bit; return substr(DIGITS, (int(v / w) % 2 ? v - w : v + w) + 1, 1) }
function type(name, bits, text,    i, k, s, size) {
    size = bits / 4; key = text; rows = no = missed = 0
    print "static const uint64_t " name "[][5] = {"
    # The zero word first, then the key, its neighbors in every bit, and unrelated words.
    row(substr("0000000000000000", 1, size)); row(key); row(substr("0000000000000000", 1, size - 1) "1")
    row(substr("ffffffffffffffff", 1, size)); row(substr("ffffffffffffffff", 1, size - 1) "e")
    s = ""
    for (i = 1; i < size; i += 2) s = substr(key, i, 2) s
    row(s)
    for (i = 1; i <= size; i++) for (k = 0; k < 4; k++) row(substr(key, 1, i - 1) changed(substr(key, i, 1), k) substr(key, i + 1))
    for (i = 0; i < 200; i++) { s = ""; for (k = 0; k < size; k++) s = s substr(DIGITS, random(16) + 1, 1); row(s) }
    print "};"
    if (!no || missed) exit 1
    main = main "    for (size_t i = 0; i < " rows "; i++) for (size_t f = 0; f < 4; f++)\n        if (fn_" name "(flags[f], (uint" bits "_t)" name \
        "[i][0]) != " name "[i][f + 1]) { printf(\"" name " case %zu\\n\", i); return 1; }\n    puts(\"" name ": " rows * 4 " cases\");\n"
}
BEGIN {
    DIGITS = "0123456789abcdef"; seed = 20261231
    split("0 1 2 255", flag, " ")
    print "#include <stdio.h>"
    type("key0", 16, "2f76"); type("key1", 16, "0001"); type("key2", 16, "ffff")
    type("key3", 32, "2f76616c"); type("key4", 32, "80000000"); type("key5", 32, "2f76762f")
    type("key6", 64, "2f76616c7565732f"); type("key7", 64, "8000000000000005"); type("key8", 64, "ffffffffffffffff")
    print "int main(void) {\n    static const uint8_t flags[] = {0, 1, 2, 255};\n" main "    return 0;\n}"
}
