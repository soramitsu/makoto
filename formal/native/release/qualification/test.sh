#!/bin/sh
# Exercise source, bundle, graph and inventory joins with controlled
# observations. This fixture never invokes a prover or qualifies an image.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/qualification.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/qualification
elif [ "$#" = 1 ]; then
    tool=$1
else
    echo 'usage: test.sh [CHECKER]' >&2
    exit 2
fi
case "$tool" in /*) ;; *) tool=$PWD/$tool ;; esac
cd "$tmp"
reject() {
    if "$tool" "$@" > partial 2> errors || [ -s partial ]; then
        echo "accepted or emitted a partial result for changed $1 inputs" >&2
        exit 1
    fi
}
hash() { shasum -a 256 | cut -d ' ' -f1; }
digest() { { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | hash; }
stage=proofs
mkdir -p "$stage/build" "$stage/source" "$stage/scalar" "$stage/encoder" "$stage/call-graph"
cert=$stage/source/norito.ofuda
core=$stage/source/norito.core
echo machine > "$stage/build/library.dylib"
image=$(hash < "$stage/build/library.dylib")
printf '%s' '{"fns":[{"name":{"module":"a","name":"start"},"intrinsic":null},{"intrinsic":"add"},{"name":{"module":"b","name":"end"},"intrinsic":null}]}' > "$core"
cat "$core" > "$stage/build/library.core.json"
echo >> "$stage/build/library.core.json"
canonical=sha256:$(digest core "$core")
jq -cn --arg id "$canonical" '{capabilities:{granted:[],used:[],reachable:[]},summary:{proved:1},definitions:"definitions",core:$id}' > "$cert"
source=sha256:$(digest ofuda "$cert")
jq -cn --arg i "$image" --arg c "$canonical" --arg s "$source" \
    '{image_sha256:$i,canonical_core:$c,source_certificate:$s}' > "$stage/build/build.json"
: > previous
"$tool" prepare . > build
jq -e '.lowering=="release"' build >/dev/null
for family in scalar guards widths loops padding tails spans; do
    jq -cn --arg i "$image" --arg c "$(hash < "$core")" --arg s "$source" --arg f "$family" \
        '{image_sha256:$i,core_sha256:$c,source_certificate:$s,entries:(if $f=="scalar" then ["a::start","_norito_generated_main"] else [$f] end)}' > "$family.json"
done
"$tool" groups . > rows
jq -e '.==[{name:"a::start"},{name:"widths",bundle:"widths"},{name:"padding",bundle:"padding"}]' rows >/dev/null
jq -cn --arg i "$image" '{image_sha256:$i,routines:2,instructions:9}' > "$stage/call-graph/report.json"
jq -cn --arg i "$image" '{image_sha256:$i,imports:{"16":"z","20":"a","24":"z"},routines:[
  {reachable:3,max_internal_stack_bytes:80,max_nested_internal_calls:1},
  {reachable:6,max_internal_stack_bytes:16,max_nested_internal_calls:2}]}' > "$stage/flow.json"
jq -cn --arg i "$image" --arg c "$(hash < "$stage/build/library.core.json")" \
    '{image_sha256:$i,core_sha256:$c,entries:[{name:"a::start"}]}' > "$stage/scalar/core-results.json"
cp "$stage/scalar/core-results.json" "$stage/encoder/core-results.json"
cp "$stage/scalar/core-results.json" progress.json
cp progress.json helper.json
echo '["a::start"]' > selected.json
echo '{"ofuda_definitions":"definitions"}' > contract.json
echo '{"name":"wrapper"}' > wrapper.json
echo '[{"symbol":"helper"}]' > generated.json
echo '{"a::start":[{"requires_helpers":["helper"]}],"b::end":[]}' > "$stage/entry-proofs.json"
echo '{"a::start":["b::end","b::end"],"b::end":[]}' > "$stage/linked-callees.json"
echo '{"model":"input"}' > "$stage/verification-sources.json"
cp "$stage/verification-sources.json" after.json
echo '{"control":true}' > mutations.json
echo '["change"]' > guard-changes.json
echo '"controlled domain"' > span-domain.json

"$tool" report . proofs-fixture partial > overview
jq -e '.remaining_core_entries==["b::end"] and .normal_return_entries==["a::start"] and
  .unproved_linked_callees=={"a::start":["b::end"]} and .normal_effect_replay_sha256==null and
  .native_guard_a2.rejected_changes==["change"] and .native_spans_a2.scope=="controlled domain" and
  .control_and_stack=={routines:2,checked_instructions:9,max_internal_stack_bytes:80,max_nested_internal_calls:2,imports:["a","z","z"]}' overview >/dev/null
reject report . proofs-fixture complete
echo '{"a::start":[{"requires_helpers":["helper"]}],"b::end":[{}]}' > "$stage/entry-proofs.json"
cp helper.json previous
"$tool" report . proofs-fixture complete > overview
jq -e --arg h "$(hash < previous)" '.all_core_entries_checked and .remaining_core_entries==[] and
    .normal_effect_replay_sha256==$h and (.whole_package_functional_refinement|not)' overview >/dev/null
jq -aS . overview > sorted
cmp sorted overview
reject report . ../proofs-invalid partial
reject report . proofs-fixture invalid
change() {
    cp "$1" original
    jq "$2" original > "$1"
    reject report . proofs-fixture partial
    mv original "$1"
}
for family in scalar guards widths loops padding tails spans; do
    change "$family.json" '.source_certificate="stale"'
    change "$family.json" '.core_sha256="stale"'
    change "$family.json" '.image_sha256="stale"'
done
change "$stage/flow.json" '.routines[0].reachable=2'
change "$stage/call-graph/report.json" '.routines=1'
change "$stage/call-graph/report.json" '.image_sha256="stale"'
change "$stage/linked-callees.json" 'del(.["a::start"])'
change "$stage/entry-proofs.json" '.other=[{}]'
change "$stage/scalar/core-results.json" '.entries=[]'
change "$stage/encoder/core-results.json" '.core_sha256="other"'
change "$stage/build/build.json" '.canonical_core="other"'
change "$cert" '.capabilities.used=["io"]'
change previous '.core_sha256="other"'
change progress.json '.image_sha256="other"'
change contract.json '.ofuda_definitions="stale"'
change generated.json '[]'
change after.json '.model="changed"'
echo 'Checked source and A2 identity, control coverage, missing helpers, caller dependencies and proof-source drift.'
