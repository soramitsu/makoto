#!/usr/bin/env bash
# Verify the observer reader against a short interleaved log, including
# nonzero offsets, a zero suffix and both EOF records.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-echo-test.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${ECHO_TRACE:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    ECHO_TRACE=$work/target/debug/echo_trace
fi
printf '%s\n' 'A 1 0 0 2 ' 'A 1 0 0 3 ' 'C 1 0 0 0 ' \
    'R 2 1 1 1 216123' 'R 3 0 3 2 000a00' 'S 3 0 2 2 000a00' \
    'R 3 0 3 0 000a00' 'C 3 0 0 0 ' 'R 2 1 1 1 210a23' \
    'S 2 1 2 2 21610a23' 'R 2 1 1 0 213f23' 'C 2 0 0 0 ' \
    'P 610a 610a' 'P 000a 000a' > "$work/log"
"$ECHO_TRACE" calls "$work/log" > "$work/Calls.lean"
(cd "$work" && printf '%s  Calls.lean\n' f5ebb4d63e01b6aff79477c8277e1f6080e3270ffb8dc81ed6ac8d6403990097 | shasum -a 256 -c -)
[[ $(grep -c '= false := by decide' "$work/Calls.lean") == 18 ]] || exit 1
for edit in 's/^A 1 0 0 2/A 1 0 0 3/' '/^C 1 /d' 's/^C 2 0 0 0/C 2 0 0 -1/' \
    's/^R 2 1 1 0/S 2 1 1 0/' 's/^R 3 0 3 0/R 3 0 3 -1/' 's/^R 2 1 1 1/R 1 1 1 1/' \
    '/^P 000a/d' 's/000a00/zz/' 's/^S 2 /X 2 /'; do
    sed "$edit" "$work/log" > "$work/changed"
    if "$ECHO_TRACE" calls "$work/changed" > "$work/out" 2> "$work/error"; then
        echo 'Accepted an invalid handle, transfer or EOF record' >&2
        exit 1
    fi
    [[ ! -s $work/out ]] || exit 1
    grep -q 'Echo release, runtime identity or call sequence mismatch' "$work/error"
done
echo 'Reproduced both interleaved trace proofs and rejected nine changed logs.'

# The bounded Core interpreter emits one accepted connection per log.
printf '%s\n' 'A 1 0 0 2 ' 'C 1 0 0 0 ' 'R 2 0 3 2 610a00' \
    'S 2 0 2 2 610a00' 'R 2 0 3 0 610a00' 'C 2 0 0 0 ' \
    'P 610a 610a' > "$work/one"
"$ECHO_TRACE" windows "$work/one" > "$work/windows"
printf '%s\n' 'Core TCP windows: [(False, 0, 3, 2), (True, 0, 2, 2), (False, 0, 3, 0)]' |
    cmp - "$work/windows"
if "$ECHO_TRACE" windows "$work/log" > "$work/out" 2> "$work/error"; then
    echo 'Accepted interleaved calls for an isolated handler' >&2
    exit 1
fi
[[ ! -s $work/out ]] || exit 1
echo 'Matched isolated Core windows and rejected an extra connection.'
