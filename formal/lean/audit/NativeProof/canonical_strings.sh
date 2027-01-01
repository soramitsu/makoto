#!/usr/bin/env bash
# Observe every Unicode scalar value in the production writer of canonical
# JSON and check that the generated Lean table still matches the reviewed
# alphabet. A digest field and a value with every kind of node have an
# expected spelling from another program and from the specification.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/runner/generate.sh"
work=$tmp
. "$here/production/tools.sh"
production_observer canonical_strings CANONICAL_STRINGS

digest=$(printf 'makoto.goal.v1\0(claim)' | shasum -a 256)
printf '"sha256:%s"\n' "${digest%% *}" > digest.expected
printf '%s' '{"b":[1,-9223372036854775808,0],"a":{"z":null,"é":true,"y":false},"B":"x","":9223372036854775807,"aa":[],"ab":{}}' > value
printf '%s\n' '{"":9223372036854775807,"B":"x","a":{"y":false,"z":null,"é":true},"aa":[],"ab":{},"b":[1,-9223372036854775808,0]}' > value.expected
printf '9223372036854775808' > wide

# Whether the observations of a writer are those of the reviewed table and
# of the expected fields.
observe_writer() {
    "$1" > observed && "$1" digest '(claim)' > digest && "$1" value value > canonical
}
unchanged() {
    "$NATIVE_PROOF_AUDIT" table > changed && cmp -s generated changed &&
        cmp -s digest.expected digest && cmp -s value.expected canonical
}

observe_writer "$CANONICAL_STRINGS"
"$NATIVE_PROOF_AUDIT" table > generated || { echo "Incomplete Unicode traversal or escape table" >&2; exit 1; }
check_source CanonicalStringSource
unchanged || { echo "Another digest field or canonical value" >&2; exit 1; }
if "$CANONICAL_STRINGS" value wide > /dev/null 2>&1; then echo "Accepted an integer above 64 bits" >&2; exit 1; fi

if [[ $mutations = 1 ]]; then
    count=0
    mkdir replaced
    while IFS=$'\t' read -r module file before after <&3; do
        production_change "$root/toolchain/$file" "$before" "$after" > "replaced/$module.mkt"
        writer=
        production_observer canonical_strings writer "$module=$tmp/replaced/$module"
        if observe_writer "$writer" 2> observed.err && unchanged; then
            echo "Unobserved string-writer mutation $before" >&2
            exit 1
        fi
        count=$((count + 1))
    done 3< "$here/production/strings.tsv"
    [[ $count = 9 ]] || exit 1
fi
echo "Checked all 1,112,064 Unicode scalar values with the production writer."
