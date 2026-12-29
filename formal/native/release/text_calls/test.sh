#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/text_calls
else
    bin=$1
fi

project() {
    "$bin" "$1" "$here/../text_imports.lean.inc" "$here/constructor.lean.inc" \
        "$here/dispatch.lean.inc" "$here/setup.lean.inc" "$here/changed.lean.inc" \
        "$here/tail.lean.inc" "$here/roots.lean.inc" "$here/marshal.lean.inc"
}

reject() {
    jq "$1" "$here/fixture.json" > "$temp/changed"
    if project "$temp/changed" > "$temp/bad" 2> "$temp/error" || test -s "$temp/bad"; then
        echo "Unexpected result for $1" >&2
        exit 1
    fi
    grep -qx 'invalid Text import observations' "$temp/error"
}

project "$here/fixture.json" > "$temp/proposal"
head -1 "$temp/proposal" | jq -e '
    (.memory_sites | length) == 7 and (.internal_sites | length) == 5 and
    .utf8_retained_words == {"simdutf8::valid_utf8":150, "simdutf8::utf8_words":161} and
    ([.internal_sites[] | select(.admitted == "unreachable")] | length) == 3 and
    .mutation_checks == 5' > /dev/null
test "$(shasum -a 256 < "$temp/proposal" | cut -d ' ' -f 1)" = \
    9868f3f07c64f507cc6b129a028b1067efa7b0b25416167003058ba0a84e09b4

# Use local branches from the two fast entries to the excluded calls.
# Both transfers remain in the routine, so only the closure check fails.
reject '.routines[3][1][118] = 335544471'
reject '.routines[4][1][178] = 335544425'

# Missing calls, stale import names, unexpected probes and changed tails.
reject 'del(.routines[6])'
reject '.routines[1][1][42] = 3573751839'
reject '.imports[2][1] = "_other"'
reject '.probes = []'
reject '.routines[3][1][175] = 0'
reject '.routines[4][1][235] = 0'
reject 'del(.routines[3][2][261])'
echo 'Text transfer inventory, validator closures and nine controls passed'

# Change the source register for the assignment count. The generator
# should produce a candidate, then Lean should reject the setup equality.
if [ "${TEXT_CALLS_CHECK_LEAN:-0}" = 1 ]; then
    tail -n +2 "$temp/proposal" > "$temp/TextImportCandidate.lean"
    jq '.routines[1][1][41] += 65536' "$here/fixture.json" > "$temp/changed"
    project "$temp/changed" > "$temp/other"
    tail -n +2 "$temp/other" > "$temp/Changed.lean"
    cp "$here/../../Flow.lean" "$temp/"
    cd "$here/../../../lean"
    export LEAN_PATH="$temp"
    for name in Flow TextImportCandidate; do
        lean -j1 -DwarningAsError=true -R "$temp" -o "$temp/$name.olean" "$temp/$name.lean"
        leanchecker "$name"
    done
    if lean -j1 -DwarningAsError=true -R "$temp" "$temp/Changed.lean" > "$temp/error" 2>&1; then
        echo 'Accepted a changed assignment count register' >&2
        exit 1
    fi
    grep -q 'setup \[2853372896, 2853503970\]' "$temp/error"
    echo 'Checked the linked transfer proofs and rejected a changed count register'
fi
