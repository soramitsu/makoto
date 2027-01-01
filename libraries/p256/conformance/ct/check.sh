#!/bin/sh
# Check the arm64 machine code of the secret paths of p256.
#   sh check.sh SHAPE [self-test [TEXT...]]
# SHAPE is library, sign_only, pubkey_only, driver, library-checked or
# driver-checked, or a directory with the files release.c and core.txt of
# another program. If the directory has the file program, the check compares
# the machine code in it, otherwise that of a program it links. self-test also
# puts faults into the C, which the check must notice. With TEXT, only faults
# whose description or function has one of the texts. common.sh describes the
# settings.
set -eu
usage() {
    echo "usage: $0 SHAPE [self-test [TEXT...]]" >&2
    exit 2
}
[ "$#" -ge 1 ] || usage
shape=$1
shift
self_test=0
if [ "$#" -gt 0 ]; then
    [ "$1" = self-test ] || usage
    self_test=1
    shift
fi
case $shape in
    library | sign_only | pubkey_only | driver | library-checked | driver-checked) archive=1 ;;
    *)
        archive=0
        if [ ! -f "$shape/release.c" ] || [ ! -f "$shape/core.txt" ]; then
            echo "$shape is no known shape and has no release.c and core.txt" >&2
            exit 2
        fi
        ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/common.sh"
if [ "$archive" = 1 ]; then archived "$shape"; else cp "$shape/release.c" "$shape/core.txt" "$work/"; fi
library=
case $shape in library | library-checked) library=library ;; esac
build_checker

listing() { # NAME ARGUMENT...
    name=$1
    shift
    compile "$@" -c "$work/$name.c" -o "$work/$name.o"
    objdump -d -r --no-show-raw-insn "$work/$name.o" > "$work/$name.s"
}
echo "p256 machine-code check, shape $shape, $target, $(clang --version | head -n 1), stack probes on (-fstack-check)"
listing release
good=1
# shellcheck disable=SC2086
"$work/p256_ct" report "$work/core.txt" "$work/release.c" "$work/release.s" $library || good=0
if grep -q '^int main' "$work/release.c"; then
    echo "6. The linked program"
    program=$work/linked
    if [ "$archive" = 0 ] && [ -f "$shape/program" ]; then
        program=$shape/program
    else
        # It is not run, so functions of the runtime may be missing.
        compile "$work/release.c" -Wl,-undefined,dynamic_lookup -o "$program"
    fi
    objdump -d --no-show-raw-insn "$program" > "$work/linked.s"
    "$work/p256_ct" linked "$work/release.s" "$work/linked.s" "the linked program" || good=0
fi
if [ "$good" = 1 ]; then echo "RESULT: PASS"; else echo "RESULT: FAIL"; fi
[ "$self_test" = 1 ] || exit "$((1 - good))"

echo "Self-test: each fault in the C must be caught (pass-moved: must pass, with the r/s tests public by sig_half_is_zero outside sign_core)"
faults=$("$work/p256_ct" faults "$@")
caught=1
tested=0
for fault in $faults; do
    status=0
    "$work/p256_ct" change "$fault" "$work/core.txt" "$work/release.c" "$work/fault$fault.c" || status=$?
    [ "$status" != 3 ] || continue
    [ "$status" = 0 ] || exit 1
    tested=$((tested + 1))
    listing "fault$fault" -w
    # shellcheck disable=SC2086
    "$work/p256_ct" judge "$fault" "$work/core.txt" "$work/fault$fault.c" "$work/fault$fault.s" $library || caught=0
done
if [ "$tested" = 0 ]; then
    echo "No fault with these texts applies to this program." >&2
    caught=0
fi
if [ "$caught" = 1 ]; then echo "SELF-TEST: PASS"; else echo "SELF-TEST: FAIL"; fi
[ "$good$caught" = 11 ]
