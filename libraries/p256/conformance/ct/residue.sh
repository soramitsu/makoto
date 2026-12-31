#!/bin/sh
# Check that the secret entry points leave no secret on the stack.
#   sh residue.sh
# residue/harness.c calls each exported function of the archived release C and
# then looks for pieces of the secrets in the stack below main. The same with
# copies of the C without the scrub, or without the scrub and the wipes, must
# find some. A Makoto program cannot read memory that it did not write, so the
# harness is C, and residue/trampoline.s records the registers after each call.
# common.sh describes the settings.
set -eu
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/common.sh"
archived library
build_checker
for copy in no-scrub no-scrub-no-wipe zero-call-used-regs; do
    "$work/p256_ct" variant "$copy" "$work/core.txt" "$work/release.c" "$work/$copy.c"
done

# Run one copy. A release and a build that clears registers must leave
# nothing, the other two something.
good=1
run() { # NAME none|some
    compile -c "$work/$1.c" -o "$work/$1.o"
    clang -target "$target" -std=c11 -O0 -w "$here/residue/harness.c" "$here/residue/trampoline.s" "$work/$1.o" -o "$work/$1"
    status=0
    # The key, digest and nonce of RFC 6979 A.2.5, then the pieces to find.
    # shellcheck disable=SC2046
    "$work/$1" $(cat "$here/residue/arguments") > "$work/output" 2>&1 || status=$?
    last=$(tail -n 1 "$work/output")
    found=$(echo "$last" | sed -n 's/^calls succeeded, .*, \([0-9]*\) residues$/\1/p')
    right=0
    if [ "$status" = 0 ] && [ -n "$found" ]; then
        if [ "$2" = none ] && [ "$found" = 0 ]; then right=1; fi
        if [ "$2" = some ] && [ "$found" -gt 0 ]; then right=1; fi
    fi
    if [ "$right" = 1 ]; then verdict='ok  '; else verdict=FAIL good=0; fi
    if [ "$2" = none ]; then wanted='expected none'; else wanted='expected residues'; fi
    printf '%s %-18s %s, %s\n' "$verdict" "$1" "$wanted" "$last"
    if [ "$2" = none ] || [ "$right" = 0 ]; then sed '$d; s/^/     /' "$work/output"; fi
    words=$(echo "$last" | sed -n 's/.* patterns, \([0-9]*\) register residues.*/\1/p')
    printf '     %-20s %s secret words in registers after the calls\n' "$1" "${words:-unknown}" >> "$work/registers"
}
echo "p256 stack residue check, $target, $(clang --version | head -n 1)"
run release none
run no-scrub some
run no-scrub-no-wipe some
run zero-call-used-regs none
echo "Registers the library returns with (caller-saved x0..x17 and q0..q31, informative):"
cat "$work/registers"
if [ "$good" = 1 ]; then result=PASS; else result=FAIL; fi
echo "RESULT: $result (stack only; registers are not cleared by the shipped code, see NOTES.md)"
[ "$good" = 1 ]
