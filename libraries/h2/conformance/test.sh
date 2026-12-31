#!/bin/sh
# Compare the h2 library with an independent reference, and play the server to
# its connection engine.
#   sh test.sh                      every test
#   sh test.sh codec|engine SEED COUNT
#                                   random tests with another seed
# BIN selects the Makoto tools. SANITIZE=1 adds the C sanitizers. The tests
# against curl and Node are in interop/test.sh.
set -eu
if [ "$#" -ne 0 ] && [ "$#" -ne 3 ]; then
    echo "usage: $0 [codec|engine SEED COUNT]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-h2.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
build() { # COMMAND NAME
    "$bin/makoto-package" "$1" "$here" > "$work/$2.c"
    set -- "$work/$2.c" -o "$work/$2"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type "$@"
}

# A failed contract of the library stops the program.
build build-checked checked
if [ "$#" -eq 3 ]; then
    "$work/checked" "$@"
    exit 0
fi
counted() { # TEST SEED COUNT, the expected counts on standard input
    cat > "$work/expected"
    "$work/checked" "$@" > "$work/counts" || { cat "$work/counts"; exit 1; }
    cat "$work/counts"
    cmp "$work/expected" "$work/counts"
}
counted codec 7 300 <<'EOF'
rfc7541-C: 16 pass, 0 fail
hpack-decode-random: 1063 pass, 0 fail
hpack-malformed-accepted: 184 pass, 0 fail
hpack-malformed-rejected: 716 pass, 0 fail
hpack-encode-roundtrip: 300 pass, 0 fail
hpack-encode-no-huffman: 162 pass, 0 fail
huffman-encode: 600 pass, 0 fail
huffman-decode-valid: 410 pass, 0 fail
huffman-decode-invalid: 190 pass, 0 fail
frame-parse: 300 pass, 0 fail
EOF
counted engine 11 200 <<'EOF'
engine-exchange: 19 pass, 0 fail
engine-continuation: 9 pass, 0 fail
engine-limits: 52 pass, 0 fail
engine-protocol-errors: 165 pass, 0 fail
engine-stream-errors: 130 pass, 0 fail
engine-flow: 17 pass, 0 fail
engine-control: 76 pass, 0 fail
engine-partial: 5 pass, 0 fail
engine-random-session: 1733 pass, 0 fail
engine-random-session-output: 200 pass, 0 fail
EOF

# The digests are of the calls and answers of the retired Python programs.
build build plain
traced() { # DIGEST TEST SEED COUNT
    want=$1
    shift
    "$work/plain" trace "$@" > "$work/trace"
    test "$(digest < "$work/trace")" = "$want"
}
traced b3b2aa48f7c194e315008fe9ee476c3f4a37f189e372d61f1cbc7bdf97100aa7 codec 7 300
traced e4897f60f4fd71ce2a433a34454b17e4369103d943d2319472449f336436587c engine 11 200

refused() { # STATUS ARGUMENT...
    want=$1
    shift
    got=0
    "$work/plain" "$@" > "$work/refusal" 2>&1 || got=$?
    if [ "$got" -ne "$want" ]; then
        echo "Status $got instead of $want: $*" >&2
        exit 1
    fi
}
# A wrong answer to one of these calls must be noticed.
for call in 1 10 20 30; do refused 1 codec 7 2 "$call"; done
for call in 2 50 150 350 450 750; do refused 1 engine 11 1 "$call"; done
refused 2
refused 2 codec
refused 2 codec 7
refused 2 codec x 1
refused 2 frames 7 1
refused 2 engine 11 1 2 3
refused 2 trace codec 7 1 5
echo "h2 agrees with the reference. Ten wrong answers and seven argument lists were refused."
