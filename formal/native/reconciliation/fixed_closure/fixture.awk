# Synthetic programs with the same lane order and trial totals.
function le(n, width,     i, text) {
    text = ""
    for (i = 0; i < width; i++) {
        text = text sprintf("%02x", n % 256)
        n = int(n / 256)
    }
    return text
}
function emit(event, lane, word,     n) {
    n = int(steps[event] / total[event])
    if (count[event] < steps[event] % total[event]) n++
    count[event]++
    print le(event, 1) le(lane, 1) pin le(n, 4) substr(zeros, 1, 8 * (n - 1)) le(word, 4)
}
BEGIN {
    for (i = 0; i < 64; i++) pin = pin "61"
    for (i = 0; i < 512; i++) zeros = zeros "00000000"
    steps[5] = 111952
    steps[6] = 12600
    steps[7] = 12570
    steps[8] = 12520
    steps[9] = 5490
    total[5] = 384
    total[6] = total[7] = total[8] = 230
    total[9] = 100
    for (i = 0; i < 384; i++) emit(5, 255, 0)
}
{
    for (j = 0; j < $2; j++) {
        for (k = 6; k < ($1 == 16 ? 9 : 10); k++) emit(k, j, $3)
    }
}
