# Cases for the functions of byte-loops.mkt, with the result of each function
# by the meaning of its source and not by the code of any compiler. COUNT is
# the number of functions over bytes: three, or seven with those that need
# wide integers. A line of CASES has the function and its arguments, each
# slice after its length. A line of EXPECTED has the result and, for the
# functions over words, the output slice.
# Every input stays within the slices.
function random(n) { seed = seed * 16807 % 2147483647; return int(seed / 8) % n }
# A length far from the others is TOP * 2^63 + LOW.
function far(k) { return k <= 7 ? "0 " small[k] : k == 8 ? "1 0" : k == 9 ? "2 -6" : "2 -1" }
function text_of(k) { return k <= 7 ? small[k] : k == 8 ? "9223372036854775808" : k == 9 ? "18446744073709551610" : "18446744073709551615" }
# Whether i < m - n, for whole numbers of any size.
function below(i, m, n,    x, y) {
    split(m, x, " "); split(n, y, " ")
    if (x[1] != y[1]) return x[1] > y[1]
    return i < x[2] - y[2]
}
function bytes(id, a, m, b, n,    i, x, y) {
    if (id == 0) {
        for (i = 0; i < m && i < n; i++) { x = p[a + i]; y = p[b + i]; if (x != y) return x < y ? 0 : 2 }
        return i < m ? 2 : i < n ? 0 : 1
    }
    if (id == 1) {
        if (m != n) return 0
        for (i = 0; i < n; i++) if (p[a + i] != p[b + i]) return 0
        return 1
    }
    if (id == 2) { for (i = 0; i < m && i < n && p[a + i] == p[b + i]; i++) ; return i }
    for (i = 0; a + i < len && b + i < len; i++) {
        x = p[a + i]; y = p[b + i]
        if (id == 3) { if (!below(i, m, n)) break; if (x != y) return i }
        if (id == 4) { if (!below(i, m, n)) return i + 2000; if (x != y) return x < y ? 3 : 5 }
        if (id == 5) { if (!below(i, m, n)) break; if (x != y) return i }
        if (id == 6 && x != y) return i * 65536 + p[i] * 256 + p[0]
    }
    return i + 1000
}
function words(id, limit,    i, j, k, lo, hi, mid) {
    i = j = k = 0
    if (id == 0) { for (; i < nx; i++) if (x[i] < limit) out[k++] = x[i]; return k }
    if (id == 1) {
        while (i < nx && j < ny) if (x[i] == y[j]) { out[k++] = x[i]; i++; j++ } else if (x[i] < y[j]) i++; else j++
        return k
    }
    if (id == 2) {
        while (i < nx || j < ny) if (j == ny || (i < nx && x[i] <= y[j])) out[k++] = x[i++]; else out[k++] = y[j++]
        return k
    }
    # The first of the pairs whose second word is not below the limit.
    lo = 0; hi = int(nx / 2)
    while (lo < hi) { mid = int((lo + hi) / 2); if (x[mid * 2 + 1] < limit) lo = mid + 1; else hi = mid }
    return lo
}
function sorted(to, n,    i, last) {
    last = 0
    for (i = 0; i < n; i++) {
        last += step[random(4) + 1]
        if (last > 4294967295) last = 4294967295
        to[i] = last
    }
}
function list(from, n,    i, s) { s = n; for (i = 0; i < n; i++) s = s " " from[i]; return s }
BEGIN {
    seed = 88172645
    split("0 1 3 4 7 8 9 15 16 17 31 32 33 40 63 64 65 70", halves, " ")
    split("0 1 127 128 255", edge, " ")
    split("0 1 3 8 21 64 65", small, " ")
    step[1] = 0; step[2] = 1; step[3] = 2; step[4] = 268435455
    MAX = "18446744073709551615"
    for (round = 0; round < 756; round++) {
        # Two ranges of one buffer. The second often repeats the first with one changed byte.
        half = halves[round % 18 + 1]
        for (i = 0; i < half; i++) p[i] = p[half + i] = edge[random(5) + 1]
        len = 2 * half
        if (half && round % 3) { i = half + random(half); p[i] = random(256) }
        short = random(half + 1)
        r = round % 7
        a = 0; m = half; b = half; n = half
        if (r == 0) n = short
        if (r == 1) m = short
        # Overlapping and identical ranges, and empty ranges at the end.
        if (r == 2) { a = short; m = len - short; b = 0; n = len }
        if (r == 3) { a = short; b = short }
        if (r == 4) { a = len; m = 0; b = 0 }
        if (r == 5) { a = MAX; m = 0; n = 0 }
        buffer = list(p, len)
        for (id = 0; id < COUNT; id++) {
            if (id < 3) { bounds = a " " m " " b " " n; result = bytes(id, a, m, b, n) }
            else {
                g = random(10) + 1; h = random(10) + 1
                bounds = a " " text_of(g) " " b " " text_of(h)
                result = bytes(id, a, far(g), b, far(h))
            }
            print id, buffer, bounds > CASES
            print result > EXPECTED
            cases++; per[id, result] = 1
        }
        nx = round % 19; ny = random(19)
        sorted(x, nx); sorted(y, ny)
        i = random(19); limit = i < nx ? x[i] : 4294967295
        for (id = 0; id < 4; id++) {
            room = id == 0 ? nx : id == 1 ? (nx < ny ? nx : ny) : id == 2 ? nx + ny : 0
            # The exact room is the smallest that the entry test can accept.
            for (spare = 0; spare <= 3; spare += 3) {
                for (i = 0; i < room + spare; i++) out[i] = 7
                print COUNT + id, list(out, room + spare), list(x, nx), list(y, ny), limit > CASES
                result = words(id, limit)
                s = result
                for (i = 0; i < room + spare; i++) s = s " " out[i]
                print s > EXPECTED
                cases++
            }
        }
    }
    print cases " cases"
}
