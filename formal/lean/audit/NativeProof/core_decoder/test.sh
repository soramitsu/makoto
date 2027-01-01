#!/usr/bin/env bash
# The reduced input has repeated subtrees, empty containers, a quoted
# token and two nested mutation paths. It is not an executable kernel.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-core-fragments.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${CORE_DECODER:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    CORE_DECODER=$work/target/debug/core_decoder
fi
fixture=$here/fixture
generate() {
    "$CORE_DECODER" "$1" "$fixture/ids.json" "$here/DecodedCore.lean.in" "$2"
}
mkdir "$work/good" "$work/bad"
[[ $(generate "$fixture/core.json" "$work/good") == 0 ]] || exit 1
(cd "$work/good" && shasum -a 256 -c "$fixture/expected.sha256")
refuse() {
    if generate "$work/edit" "$work/bad" > "$work/out" 2> "$work/err"; then
        echo 'Accepted a noncanonical fragment or missing mutation' >&2
        exit 1
    fi
    [[ ! -s $work/out && ! -e $work/bad/CoreBytes0.lean ]] || exit 1
    grep -q 'Invalid canonical Core' "$work/err"
}
{ cat "$fixture/core.json"; printf '\n'; } > "$work/edit"
refuse
for pattern in 's/"Eq"/"Ge"/g' 's/"U64"/"U32"/g' 's/"Add"/"Sub"/g' \
    's/"Let"/"Assign"/g' 's/true/-1/' 's/true/"\\t"/' 's/true/"\\u00e4"/' \
    's/"fns":/"fns":[],"fns":/'; do
    sed "$pattern" "$fixture/core.json" | tr -d '\n' > "$work/edit"
    refuse
done
echo 'Matched the fragment proofs and both mutations and refused nine malformed inputs.'
