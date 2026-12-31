# Cases for the functions of byte-order.mkt, with the result of each function
# by the meaning of its source and not by the code of any compiler. A line of
# CASES is A M B N LENGTH, a flag per function and the bytes. The flag is 0
# where the function faults, because a release has no result there. A line of
# EXPECTED has the results, with - for a fault.
# Every length from 0 to 40 has a difference at every byte, for each pair of
# bytes around the sign bit.
function byte(i) { if (i < 0 || i >= len) { fault = 1; return -1 } return p[i] }
# MAX is the largest usize. An access near it is outside of every buffer.
function at(start, i) { return start == MAX ? -1 : start + i }
function order(a, m, b, n,    i, x, y) {
    for (i = 0; less(i, m) && less(i, n); i++) {
        x = byte(at(a, i)); y = byte(at(b, i))
        if (fault) return
        if (x != y) return x < y ? 0 : 2
    }
    return less(i, m) ? 2 : less(i, n) ? 0 : 1
}
function descending(a, m, b, n,    i, x, y, least) {
    least = m == MAX ? n : n == MAX ? m : m < n ? m : n
    for (i = 0; less(i, least); i++) {
        x = byte(at(a, i)); y = byte(at(b, i))
        if (fault) return
        if (y > x) return 9
        if (y < x) return 4
    }
    # Only one of the two starts can be MAX here, and then nothing was compared.
    if (a == MAX || b == MAX) { if ((a == MAX ? b : a) + i > 0) { fault = 1; return } return MAX }
    return a + b + 2 * i
}
function equal(a, m, b, n,    i, x, y) {
    if (m != n) return 0
    for (i = 0; less(i, n); i++) {
        x = byte(at(a, i)); y = byte(at(b, i))
        if (fault) return
        if (x != y) return 0
    }
    return 1
}
function position(a, m, b, n,    i, x, y) {
    for (i = 0; less(i, m) && less(i, n); i++) {
        x = byte(at(a, i)); y = byte(at(b, i))
        if (fault) return
        if (x != y) return i
    }
    return i + 1000
}
function less(i, limit) { return limit == MAX || i < limit }
function see(id, result) {
    if (fault) { result = "-"; faults++ } else returned++
    if (!((id, result) in seen)) { seen[id, result] = 1; kinds[id]++ }
    line = line (id == 1 ? "" : " ") result
    flags = flags (fault ? " 0" : " 1")
    fault = 0
}
function try(a, m, b, n,    i, text) {
    line = flags = ""
    see(1, order(a, m, b, n)); see(2, descending(a, m, b, n)); see(3, equal(a, m, b, n)); see(4, position(a, m, b, n))
    text = a " " m " " b " " n " " len flags
    for (i = 0; i < len; i++) text = text " " p[i]
    print text > CASES
    print line > EXPECTED
    cases++
}
function reset(    i) { for (i = 0; i < n; i++) p[i] = p[start + i] = base[i]; for (i = n; i < start; i++) p[i] = 85 }
function flip(v) { return v >= 128 ? v - 128 : v + 128 }
BEGIN {
    MAX = "18446744073709551615"
    split("0 127 128 255", edge, " ")
    for (n = 0; n <= 40; n++) {
        # The gap moves the second range through every alignment.
        start = n + n % 9
        len = start + n
        for (i = 0; i < n; i++) base[i] = edge[(i * 5 + n) % 4 + 1]
        reset()
        try(0, n, start, n)
        for (spot = 0; spot < n; spot++) {
            for (g = 1; g <= 4; g++) for (h = 1; h <= 4; h++) if (g != h) {
                reset()
                p[spot] = edge[g]; p[start + spot] = edge[h]
                # The bytes after a difference often have the opposite order.
                if (spot + 1 < n) { p[spot + 1] = edge[h]; p[start + spot + 1] = edge[g] }
                try(0, n, start, n)
            }
            reset()
            p[start + spot] = flip(p[start + spot])
            # A shorter range can end before the difference, just after it, or be empty.
            for (g = 1; g <= 4; g++) {
                short = g == 1 ? 0 : g == 2 ? spot : g == 3 ? spot + 1 : n - 1
                try(0, short, start, n)
                try(start, n, 0, short)
            }
            # Ranges that overlap, or are the same.
            try(spot, len - spot, 0, len)
            try(spot, n, spot, n)
            # A limit after the end of the buffer. The difference can still come before it.
            try(0, n + 1, start, n + 1)
            try(0, n + 9, start, n + 9)
            try(start, MAX, 0, MAX)
        }
        # Starts outside the buffer, with and without anything to compare.
        reset()
        for (g = 1; g <= 3; g++) {
            far = g == 1 ? len : g == 2 ? len + 1 : MAX
            try(far, 0, 0, n)
            try(0, n, far, n)
        }
    }
    for (id = 1; id <= 4; id++) if (kinds[id] < 3 || !((id, "-") in seen)) { print "the cases show too little of function " id; exit 1 }
    print cases " cases, " returned " results and " faults " faults"
}
