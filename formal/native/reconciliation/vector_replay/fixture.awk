# Emit binary trial fixtures as hexadecimal. The synthetic code words
# are all zero. Header lengths include instructions only.
function le(n, width,     i, text) {
    text = ""
    for (i = 0; i < width; i++) {
        text = text sprintf("%02x", n % 256)
        n = int(n / 256)
    }
    return text
}
function zeros(n,     i, text) {
    text = ""
    for (i = 0; i < n; i++) text = text "00"
    return text
}
function frame(n, first,     j, word) {
    print le(120 + 136 * n, 8) empty
    for (j = 0; j < n; j++) {
        word = first + j
        print le(word, 8) le(1 + (word - 1) % 558, 8) empty
    }
}
BEGIN {
    empty = zeros(120)
    if (mode == "groups") {
        print le(size, 8)
        exit
    }
    if (mode == "frames") {
        for (i = 0; i < 4; i++) frame(2317, 1)
        for (i = 0; i < 3; i++) {
            frame(21, 2318)
            frame(3, 2339)
        }
        exit
    }
    for (j = 0; j < 64; j++) pin = pin "61"
}
{
    kind = $1
    programs = $2
    instructions = $3
    n = int(instructions / programs)
    a = le(kind, 1) pin le(n + 1, 4) zeros(4 * (n + 1))
    b = le(kind, 1) pin le(n, 4) zeros(4 * n)
    for (i = 0; i < programs; i++) print (i < instructions % programs ? a : b)
}
