#!/bin/sh
# failure-check.sh [DIRECTORY_WITH_SELF_HOSTED_TOOLS]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tools=${1:-$here/../../../target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/evaluate-failure.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

# Validate full diagnostics, status and the absence of a partial report.
run() {
    status=0
    "$tool" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" != "$expect" ] || [ -s "$tmp/out" ]; then
        echo "failure $1 returned $status, expected $expect without output" >&2
        exit 1
    fi
    diff -u "$tmp/expected" "$tmp/err"
}

sample() {
    expect=1
    printf '%s\n' "$2" > "$tmp/expected"
    run sensor::read 'i8 bool BigUint' "$tmp/rows" 1 "$1"
}

reject() {
    expect=2
    echo 'learn: invalid evaluation failure or input rows' > "$tmp/expected"
    run "$@"
}

printf '%s\n' '127 0 99' '-128 1 340282366920938463463374607431768211456' '5 0 6' > "$tmp/rows"
prefix='sensor::read failed at input [-128, true, 340282366920938463463374607431768211456]'
hint='Restrict the inputs with --bounds or --inputs'
awk 'BEGIN { for (i=0; i<65536; i++) print i }' > "$tmp/many"
awk 'BEGIN { for (i=0; i<65536; i++) printf "9"; print "" }' > "$tmp/wide"
printf '0\n1\n' > "$tmp/bits"
ln -s bits "$tmp/link"
for compiler in seed checked; do
    tool=$tmp/failure-$compiler
    sh "$here/failure-build.sh" "$tools/makoto-$compiler" "$tool"
    sample precondition 'input row 1 violates the precondition of sensor::read'
    for ordinal in 1 2 4294967295; do
        sample "unknown_$ordinal" "$prefix: cannot decide sensor::read#entry.precondition.$ordinal"
    done
    sample trap 'evaluate: checked call failed for sensor::read at input row 1'
    sample steps "$prefix: resource limit: more than 10000000 execution steps. $hint"
    sample depth "$prefix: resource limit: call depth above 2000. $hint"
    sample check "$prefix: a runtime check does not hold"
    sample undecided "$prefix: cannot decide a runtime check within the specification limits"
    sample 'check_sensor::read#d.postcondition.2' "$prefix: sensor::read#d.postcondition.2 does not hold"
    sample 'check_callee::inner#s0.precondition.1' "$prefix: callee::inner#s0.precondition.1 does not hold"
    for class in bounds overflow div_zero shift unreachable variant; do
        sample "fault_callee::inner#s12.$class.1" "$prefix: fault callee::inner#s12.$class.1"
    done
    echo 'm::f failed at input [false]: m::f#s1.assert.1 does not hold' > "$tmp/expected"
    run m::f bool "$tmp/bits" 0 'check_m::f#s1.assert.1'
    echo 'm::f failed at input [65535]: a runtime check does not hold' > "$tmp/expected"
    run m::f u16 "$tmp/many" 65535 check
    printf 'm::f failed at input [%s]: a runtime check does not hold\n' "$(cat "$tmp/wide")" > "$tmp/expected"
    run m::f BigInt "$tmp/wide" 0 check

    for tag in bogus unknown unknown_ unknown_0 unknown_01 unknown_-1 unknown_+1 \
        unknown_4294967296 unknown_18446744073709551616 'unknown_1 extra' 'unknown_1.2' \
        check_ fault_ fault_div_zero 'fault_m::f#d.bounds.1' 'fault_m::f#s0.bounds.0' \
        'fault_m::f#s0.bounds.01' 'check_m::f#s0.assert.0' \
        'fault_m::f#s0.unknown.1' 'check_m::f#s0.bounds.1' 'check_m::f#d.postcondition.01' \
        'check_m::f#s4294967296.assert.1' 'check_m::f#s2.assert.4294967296' \
        'check_m::f#s01.assert.1' 'check_m::f#s1.assert.1 extra'; do
        reject m::f bool "$tmp/bits" 0 "$tag"
    done
    for index in -1 +1 01 2 65536; do reject m::f bool "$tmp/bits" "$index" check; done
    reject m::f bool "$tmp/bits" 1 precondition extra
    reject m::f bool "$tmp/bits" 1
    reject 'm::f x' bool "$tmp/bits" 0 check
    reject m::f bool "$tmp/link" 0 check
    reject m::f u08 "$tmp/bits" 0 check
    reject m::f 'bool bool' "$tmp/bits" 0 check
    reject m::f 'u8 bool BigUint' "$tmp/rows" 0 check
    for bad in '' '0' '2\n' '0 0\n' '0\n\n' '0\n1' '0\n01\n'; do
        printf '%b' "$bad" > "$tmp/bad"
        reject m::f bool "$tmp/bad" 0 precondition
    done
    { printf 1; cat "$tmp/wide"; } > "$tmp/bad"
    reject m::f BigUint "$tmp/bad" 0 check
    { cat "$tmp/many"; echo 65536; } > "$tmp/bad"
    reject m::f u32 "$tmp/bad" 0 check
    echo "$compiler matched saved-call diagnostics and refused invalid tags, indices and rows"
done
