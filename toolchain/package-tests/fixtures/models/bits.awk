# The bitwise operations of every two numbers. A number is two lines: 1 for a
# negative one, and the hexadecimal digits of it or of its complement. The
# result is an expression for bc with ibase=16.
BEGIN {
    n = 0; digits = "0123456789ABCDEF"
    for (a = 0; a < 16; a++) for (b = 0; b < 16; b++) {
        both = 0; x = a; y = b
        for (bit = 1; bit < 16; bit *= 2) { if (x % 2 && y % 2) both += bit; x = int(x / 2); y = int(y / 2) }
        meet[a, b] = both
    }
}
NR % 2 { negative[n + 0] = $1 }
NR % 2 == 0 { len[n] = length($1); for (k = 1; k <= len[n]; k++) digit[n, len[n] - k] = index(digits, substr($1, k, 1)) - 1; n++ }
function combine(op, i, j,    top, k, a, b, r, minus, text) {
    a = negative[i] ? 15 : 0; b = negative[j] ? 15 : 0
    r = meet[a, b]; if (op == "|") r = a + b - r; if (op == "^") r = a + b - 2 * r
    minus = r == 15
    top = len[i] > len[j] ? len[i] : len[j]
    for (k = 0; k < top; k++) {
        a = k < len[i] ? digit[i, k] : 0; b = k < len[j] ? digit[j, k] : 0
        if (negative[i]) a = 15 - a
        if (negative[j]) b = 15 - b
        r = meet[a, b]; if (op == "|") r = a + b - r; if (op == "^") r = a + b - 2 * r
        text = substr(digits, (minus ? 15 - r : r) + 1, 1) text
    }
    print (minus ? "-" text "-1" : text)
}
END { for (i = 0; i < n; i++) for (j = 0; j < n; j++) { combine("&", i, j); combine("|", i, j); combine("^", i, j) } }
