#!/bin/sh
# package-check.sh [TOOLS_DIR [MAKOTOC [PREBUILT_PARTS]]]
# Build and check the static sequence, graph and recursive package path.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-dynamic.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
[ "$#" -le 3 ] || exit 2
MAKOTO_TOOLS=$(CDPATH='' cd "${1:-$root/target/toolchain}" && pwd -P)
seed=$MAKOTO_TOOLS/makoto-seed
LEARN_FRONT=${2:-}
if [ -z "$LEARN_FRONT" ]; then
    KEEP="$tmp/front" sh "$root/toolchain/front/check.sh" "$seed" makotoc
    LEARN_FRONT=$tmp/front/makotoc
fi
LEARN_PARTS=${3:-$tmp/parts}
export MAKOTO_TOOLS LEARN_FRONT LEARN_PARTS
if [ "$#" -lt 3 ]; then
    mkdir "$LEARN_PARTS"
    for name in learn-publish link general-messages general-identity general-measure general-fit; do
        set -- "$seed" "$LEARN_PARTS/$name" "$name"
        if [ "$name" = general-fit ]; then set -- "$@" "$LEARN_PARTS/fit-tests"; fi
        sh "$here/../plane/build.sh" "$@"
    done
fi
"$LEARN_PARTS/fit-tests"
if [ -z "${LEARN_REVIEW_TOOL:-}" ]; then
    LEARN_REVIEW_TOOL=$tmp/review
    sh "$here/../review/build.sh" "$seed" "$LEARN_REVIEW_TOOL"
    export LEARN_REVIEW_TOOL
fi
shapes=$root/examples/learn-shapes
fixtures=$here/fixtures
learn() { sh "$here/../general/learn.sh" "$@"; }
holdout() {
    driver=$1
    shift
    sh "$root/toolchain/build-tool.sh" "$seed" "$fixtures/$driver.mkt" "$tmp/$driver" \
        --tests "$tmp/$driver-tests" -- "$@"
    "$tmp/$driver-tests"
}
mkdir "$tmp/drops" "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
cp "$shapes/Kamotsu.toml" "$tmp/drops/"
cp -R "$shapes/src" "$tmp/drops/src"
cp "$fixtures"/samples*.mkt "$tmp/drops/src/"
cp "$fixtures/inputs.json" "$tmp/drops/"
learn "$tmp/drops" --item samples::drops --as samples::preview --inputs "$tmp/drops/inputs.json" \
    --max-error 0 --selection static --architecture fold --out "$tmp/ordered"
cmp "$fixtures/samples.spec.mkt" "$tmp/ordered/src/samples.spec.mkt"
cmp "$fixtures/samples.mkt" "$tmp/drops/src/samples.mkt"
jq -e '.schema == "makoto-dynamic/1" and .teacher == "samples::drops" and .target == "samples::preview"
    and .teacher_model == "sha256:104a3ba8c7ccc35a2671699cf2fb5f993635e8c86cd45cc71b070de4e23be173"
    and .candidate_model == "sha256:d6d6c9eb89c0e2f47c518ef59a79dfbf8745cea4e958c9adf22e24df2f38b6ec"
    and .model.architecture == "fold" and .model.family == "affine" and .model.encoder == "sequence"
    and .model.linear == {"weights":[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],"bias":0} and .model.divisor == 1
    and .model.active_features == ["drops"] and .validation.exact == 32 and .validation.inputs == 32
    and .validation.inputs_digest == "sha256:c74acce716d7b4118363478c3f82b9c9cd8e4612a15aa2e9020a361e196379f9"
    and .validation.exhaustive == false and .validation.package_checks >= 4 and (has("proof") | not)' \
    "$tmp/ordered/learn.json" >/dev/null
holdout boundary "$tmp/ordered/src/samples"

learn "$shapes" --item samples::energy --as samples::preview --architecture affine \
    --inputs "$shapes/sequences.json" --max-error 0 --out "$tmp/slices" \
    --package-review --message-format json > "$tmp/message"
jq -e --slurpfile report "$tmp/slices/learn.json" '.report == $report[0] and
    .report.input_sources != .report.output_sources and
    .report.model.linear == {"weights":[2,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0],"bias":0} and
    .report.model.divisor == 1 and .report.model.active_features == ["length","sum"] and .report.validation.exact == 16' "$tmp/message" >/dev/null
pin=$(jq -er '.review_digest' "$tmp/slices/learn.json")
learn "$shapes" --item samples::energy --as samples::preview --architecture affine \
    --inputs "$shapes/sequences.json" --out "$tmp/sealed" --expect-review "$pin" \
    --message-format json > "$tmp/pinned"
cmp "$tmp/slices/learn.json" "$tmp/sealed/learn.json"
if learn "$shapes" --item samples::energy --as samples::preview --architecture affine \
    --inputs "$shapes/sequences.json" --out "$tmp/refused" --expect-review "sha256:$(printf '%064d' 0)" \
    --message-format json > "$tmp/wrong"; then exit 1; fi
jq -es 'length == 1 and .[0].kind == "diagnostic" and .[0].code == "O0915"' "$tmp/wrong" >/dev/null
[ ! -e "$tmp/refused" ] && [ ! -L "$tmp/refused" ] || exit 1
learn "$tmp/slices" --item network::influence --as network::preview --architecture affine \
    --inputs "$shapes/graphs.json" --max-error 0 --out "$tmp/graphs"
jq -e '.model.encoder == "graph" and .model.active_features == ["root_value","out_degree","in_sum"]
    and .model.linear == {"weights":[0,0,2,1,0,0,0,1],"bias":0} and .model.divisor == 1
    and .validation.exact == 16 and .validation.sampling == "provided"' "$tmp/graphs/learn.json" >/dev/null
cmp "$tmp/slices/src/samples.mkt" "$tmp/graphs/src/samples.mkt"
for module in samples network channels; do
    cmp "$shapes/src/$module.spec.mkt" "$tmp/graphs/src/$module.spec.mkt"
done
holdout guards "$tmp/graphs/src/samples" "$tmp/graphs/src/network"

learn "$root/examples/learn-recursive" --item window::drift --as window::preview --architecture affine \
    --samples 256 --out "$tmp/vector"
jq -e '.model.active_features == ["first","last"] and .validation.exact == 256
    and .validation.sampling == "generated"' "$tmp/vector/learn.json" >/dev/null
if grep -q 'while ' "$tmp/vector/src/window.mkt"; then exit 1; fi
# Recompile the published package and check the signed endpoints directly.
"$LEARN_FRONT" emit-core --std "$tmp/std" "$tmp/vector" > "$tmp/window.core"
measure=$LEARN_PARTS/general-measure
printf '%s\n' '[[],[-124],[-128,0,127],[127,3,2,-128]]' > "$tmp/windows"
"$measure" record "$tmp/window.core" window::drift window::preview --inputs "$tmp/windows" 0 > "$tmp/answers"
printf '%s\n' 0 0 255 -255 > "$tmp/expected"
tail -n 4 "$tmp/answers" | cmp - "$tmp/expected"
"$measure" replay "$tmp/window.core" window::drift window::preview --inputs "$tmp/windows" 0 "$tmp/answers" >/dev/null
# Reordering object members preserves the JSON value but breaks canonical Core.
jq -c 'to_entries | reverse | from_entries' "$tmp/window.core" > "$tmp/reordered.core"
if "$measure" record "$tmp/reordered.core" window::drift window::preview --inputs "$tmp/windows" 0 \
    > "$tmp/invalid" 2>"$tmp/error"; then exit 1; fi
test ! -s "$tmp/invalid"
sed '$s/-255/-254/' "$tmp/answers" > "$tmp/changed"
if "$measure" replay "$tmp/window.core" window::drift window::preview --inputs "$tmp/windows" 0 \
    "$tmp/changed" > "$tmp/replay" 2>&1; then exit 1; fi

refuse() {
    pkg=$1
    item=$2
    target=$3
    data=$4
    rc=0
    learn "$pkg" --item "$item" --as "$target" --max-error 0 --inputs "$data" \
        --message-format json --out "$tmp/refused" >"$tmp/output" 2>"$tmp/error" || rc=$?
    if [ "$rc" -ne 1 ] || [ -e "$tmp/refused" ] || [ -L "$tmp/refused" ] ||
        ! jq -es 'length == 1 and .[0].kind == "diagnostic" and .[0].severity == "error"
            and .[0].code == "K0603"' "$tmp/output" >/dev/null; then
        cat "$tmp/output" "$tmp/error" >&2
        exit 1
    fi
}
printf '%s\n' '[[],[256]]' > "$tmp/bad"
refuse "$shapes" samples::energy samples::preview "$tmp/bad"
printf '%s\n' '[{"value":0,"tail":null},{"value":5,"tail":{}}]' > "$tmp/bad"
refuse "$root/examples/learn-recursive" history::score history::preview "$tmp/bad"
# The three teachers agree on the entire supplied batch. In the second,
# relay calls a changed callee. In the third it calls the replacement,
# which is byte-for-byte the same function as the original leaf.
identity=$LEARN_PARTS/general-identity
cp -R "$tmp/drops" "$tmp/closure"
for variant in original changed dependent; do
    case $variant in
        original) cat "$fixtures/closure.mkt" ;;
        changed) sed '/^fn leaf/s/0u32/1u32/' "$fixtures/closure.mkt" ;;
        dependent) sed '/^fn relay/s/leaf(/preview(/' "$fixtures/closure.mkt" ;;
    esac > "$tmp/closure/src/samples.mkt"
    "$LEARN_FRONT" emit-core --std "$tmp/std" "$tmp/closure" > "$tmp/$variant.core"
    "$measure" record "$tmp/$variant.core" samples::drops samples::preview \
        --inputs "$tmp/closure/inputs.json" 0 > "$tmp/$variant.rows"
    cmp "$tmp/original.rows" "$tmp/$variant.rows"
done
expected=$("$identity" pair "$tmp/original.core" samples::drops samples::preview)
other=$("$identity" pair "$tmp/changed.core" samples::drops samples::preview)
test "$expected" != "$other"
if "$identity" pair "$tmp/changed.core" samples::drops samples::preview "$expected" \
    > "$tmp/unexpected" 2> "$tmp/error"; then exit 1; fi
test ! -s "$tmp/unexpected"
refuse "$tmp/closure" samples::drops samples::preview "$tmp/closure/inputs.json"
grep -qF 'teacher independent of the target' "$tmp/output"
jq -nc '[[],[range(4097)|0]]' > "$tmp/bad"
refuse "$shapes" samples::energy samples::preview "$tmp/bad"
for row in '{"nodes":[0],"edges":[[0,1]],"root":0}' '{"nodes":[7],"edges":[],"root":1}' \
           '{"nodes":[7],"edges":[[0]],"root":0}'; do
    printf '[{"nodes":[0],"edges":[],"root":0},%s]\n' "$row" > "$tmp/bad"
    refuse "$shapes" network::influence network::preview "$tmp/bad"
done
# A bad example or failing test must prevent publication even after fitting.
sed 's/example preview(\[\]) admits 0;/example preview([]) admits 1;/' \
    "$fixtures/samples.spec.mkt" > "$tmp/drops/src/samples.spec.mkt"
refuse "$tmp/drops" samples::drops samples::preview "$tmp/drops/inputs.json"
cp "$fixtures/samples.spec.mkt" "$tmp/drops/src/"
cat "$fixtures/package_test.mkt" >> "$tmp/drops/src/samples.mkt"
learn "$tmp/drops" --item samples::drops --as samples::preview --inputs "$tmp/drops/inputs.json" \
    --out "$tmp/auto"
jq -e --slurpfile ordered "$tmp/ordered/learn.json" '
    .model.architecture == "auto" and .validation.exact == 32 and
    .validation.package_checks == ($ordered[0].validation.package_checks + 1)' "$tmp/auto/learn.json" >/dev/null
sed 's/== 4;/== 3;/' "$tmp/drops/src/samples.mkt" > "$tmp/broken"
cp "$tmp/broken" "$tmp/drops/src/samples.mkt"
refuse "$tmp/drops" samples::drops samples::preview "$tmp/drops/inputs.json"
sh "$here/../records/check.sh" "$MAKOTO_TOOLS" "$LEARN_FRONT" "$LEARN_PARTS"
echo 'Dynamic packages passed the ordered, graph, vector, record, boundary and refusal checks.'
