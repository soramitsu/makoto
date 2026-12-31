#!/bin/sh
# Prove four routines of the fixture library with core_verify.sh, replay
# the archive and require refusals of a changed image, Core and archive.
# fixture/entries holds the name, address, method, instruction digest and
# obligation digest of each routine from the Python driver it replaces.
# Lean 4.30 and cadical have to be on the path.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/core-verify-test.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}
MAKOTO_CORE_EQUIVALENCE=${MAKOTO_CORE_EQUIVALENCE:-$(literal_build core_equivalence)}
MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-$(literal_build rup_check)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_OBSERVER MAKOTO_CORE_EQUIVALENCE MAKOTO_RUP_CHECK
cd "$work"
gzip -dc "$here/fixture/image.gz" >image
gzip -dc "$here/fixture/core.json.gz" >core
fail() { echo "$1" >&2; exit 1; }
prove() {
    image=$1 out=$2
    shift 2
    bash "$native/core_verify.sh" --core "${source:-core}" --object "$image" --output "$out" "$@"
}
entries() { jq -c '.entries|map([.name,.address,.proof,.machine_sha256,.obligation_sha256])[]' "$1/core-results.json"; }
set -- --only simdutf8::equal_byte --only sha2::rotate_right --only payload::scalar_width --only payload::fits
prove image proved "$@" >&2
entries proved | diff "$here/fixture/entries" - || fail 'a report differs from the recorded one'
prove image replayed --replay proved/core-results.json "$@" >&2
entries replayed | cmp "$here/fixture/entries" - || fail 'the replay differs'

# refuse LABEL REASON COMMAND...
refuse() {
    label=$1 reason=$2 status=0
    shift 2
    rm -rf refused
    "$@" >out 2>err || status=$?
    [ "$status" = 1 ] && [ ! -e refused/core-results.json ] || { cat err >&2; fail "accepted $label"; }
    cat out err | grep -q "$reason" || { cat out err >&2; fail "unexpected reason for refusing $label"; }
}
# equal_byte ends with MVN X0,X8. A plain move leaves the inverted mask.
"$MAKOTO_IMAGE_READER" ranges image core >ranges
place=$(jq '.[]|select(.[0]==31)|.[2]+20' ranges)
[ "$(od -An -v -t x4 -j "$place" -N 4 image | tr -d ' ')" = aa2803e0 ] || fail 'missing final inversion'
cp image changed
printf '\010' | dd of=changed bs=1 seek="$((place+2))" conv=notrunc 2>/dev/null
refuse 'a missing inversion' 'error' prove changed refused --only simdutf8::equal_byte
refuse 'the archive of another image' 'replay artifact identity mismatch' \
    prove changed refused --replay proved/core-results.json "$@"
jq -c '.fns[31].name.name="other"' core >renamed
source=renamed
refuse 'a missing function' 'missing functions: simdutf8::equal_byte' prove image refused --only simdutf8::equal_byte
source=core
folder=proved/$(jq -r .proof_directory proved/core-results.json)
retained=$(find "$folder" -name 'refutation.lrat*' | head -n 1)
[ -n "$retained" ] || fail 'no retained refutation'
rm "$retained"
: >"${retained%.gz}"
refuse 'an empty refutation' . prove image refused --replay proved/core-results.json "$@"
printf '#!/bin/sh\n' >silent
chmod +x silent
(
    export MAKOTO_CORE_EQUIVALENCE="$work/silent"
    refuse 'an empty goal' 'empty Core goal for simdutf8::equal_byte' prove image refused --only simdutf8::equal_byte
)
echo 'Matched four proved entries and five refusals.'
finished=yes
