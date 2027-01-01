#!/bin/sh
# Train, then open the published packages in a fresh process. Also exercise
# the repository's independent wide-integer objectives and example data.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
MAKOTO_TOOLS=${1:-$root/target/toolchain}
export MAKOTO_TOOLS
tmp=$(mktemp -d "${TMPDIR:-/tmp}/saved-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${EVALUATE_PARTS:-}" ]; then
    EVALUATE_PARTS=$tmp/parts
    sh "$here/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$EVALUATE_PARTS"
fi
if [ -z "${LEARN_CONSTANT_TOOLS:-}" ]; then
    LEARN_CONSTANT_TOOLS=$tmp/constants
    sh "$here/../../maintainer/learner-examples/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_CONSTANT_TOOLS" check constants
fi
if [ -z "${LEARN_REVIEW_TOOL:-}" ]; then
    LEARN_REVIEW_TOOL=$tmp/review
    sh "$here/../review/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_REVIEW_TOOL"
fi
export EVALUATE_PARTS LEARN_CONSTANT_TOOLS LEARN_REVIEW_TOOL
learn=$here/../general/learn.sh
example=$root/examples/learn-general
sh "$learn" --examples "$example/calibration.json" --out "$tmp/memorised"
sh "$learn" "$tmp/memorised" --evaluate --item model::predict --input '[200]' > "$tmp/answer"
echo 'model::predict(200) = 520' | diff -u - "$tmp/answer"

sh "$learn" "$example" --item calibration::corrected --as calibration::preview \
    --max-error 1 --compare --out "$tmp/sensor"
printf '%s\n' '[[0],[100],[255]]' > "$tmp/readings.json"
sh "$learn" "$tmp/sensor" --evaluate --item calibration::corrected --as calibration::preview \
    --inputs "$tmp/readings.json" > "$tmp/answer"
diff -u - "$tmp/answer" <<'TEXT'
input 0
  original 10
  learned  10
  error    0
input 100
  original 209
  learned  210
  error    1
input 255
  original 520
  learned  520
  error    0
2 of 3 inputs exact, maximum error 1, total error 1.
TEXT
status=0
sh "$learn" "$example" --evaluate --item calibration::corrected --as calibration::preview \
    --model "$tmp/sensor" --inputs "$tmp/readings.json" --max-error 0 --message-format json --package-review \
    > "$tmp/comparison" 2> "$tmp/error" || status=$?
test "$status" -eq 1
grep -Fq 'maximum error 1 exceeds --max-error 0' "$tmp/error"
# Training replaces the preview body and keeps its existing contract.
cmp "$example/src/calibration.spec.mkt" "$tmp/sensor/src/calibration.spec.mkt"
jq -e '.original.source_lock_digest != .learned.source_lock_digest and
    .original.sources != .learned.sources and
    (.original.review_digest | type == "string") and
    .original.review_digest == .learned.review_digest and
    [.rows[].signed_error] == [["0"],["1"],["0"]] and
    .comparison == {inputs:3,exact:2,max_error:"1",total_error:"1",limit:"0",within_limit:false}
' "$tmp/comparison" >/dev/null

# Independent integer arithmetic with division toward zero, including
# mixed signs, the exact center and a negative output.
big=$root/examples/learn-bigint
cat > "$tmp/costs" <<'ROWS'
0 0 2582249878086908589655645765662413997839159345842923047476234645543120878353599858289198198320340425142954956794951106839
340282366920938463463374607431768211456 -5 2582249878086908589654552140300022491876973268417498092767855213529262432642937593164059295587739172950095549492189185530
1606938044258990275541962092341162602522202993782792835301393 -340282366920938463463374607431768211463 -866143090
-7 13 2582249878086908589655645765662413997839159345842923047476246697578452820780666430661244012760974769591336994956000625285
ROWS
jq -Rsc 'split("\n")[:-1] | map(split(" ")[:2])' "$tmp/costs" > "$tmp/arguments"
sh "$learn" "$big" --evaluate --item cost::calculate --inputs "$tmp/arguments" --message-format json > "$tmp/results"
jq -r '.rows[] | (.input + .output) | join(" ")' "$tmp/results" | diff -u "$tmp/costs" -

# The table is FLOOR + 3 * |x - CENTER|. cost::loss has a different
# slope and center. Check the table independently of that function.
cp -R "$here/cases/wide" "$tmp/table"
cat >> "$tmp/table/src/wide.mkt" <<'MKT'

fn observed(x: BigInt) -> BigInt {
    let offset = x - 1606938044258990275541962092341162602522202993782792835301393BigInt;
    let magnitude = if offset < 0 { -offset } else { offset };
    340282366920938463463374607431768211463BigInt + 3BigInt * magnitude
}
MKT
jq -c '[.examples[][0]]' "$big/observations.json" > "$tmp/points"
sh "$learn" "$tmp/table" --evaluate --item wide::observed --inputs "$tmp/points" --message-format json > "$tmp/results"
jq -e --slurpfile ref "$big/observations.json" '
    (.rows | length) == 24 and [.rows[] | [.input[0],.output[0]]] == $ref[0].examples
' "$tmp/results" >/dev/null
center=1606938044258990275541962092341162602522202993782792835301393
floor=340282366920938463463374607431768211463
sh "$learn" "$big" --evaluate --item cost::loss --input "-$center" > "$tmp/answer"
echo "cost::loss(-$center) = $floor" | diff -u - "$tmp/answer"
# At zero the signed errors must be +2*CENTER and -2*CENTER. Only
# the real cost package needs the extension for named constants.
twice=3213876088517980551083924184682325205044405987565585670602786
for side in original learned; do
    if [ "$side" = original ]; then
        expected=$twice
        set -- "$big" --evaluate --item cost::loss --as wide::observed --model "$tmp/table"
    else
        expected=-$twice
        set -- "$tmp/table" --evaluate --item wide::observed --as cost::loss --model "$big"
    fi
    sh "$learn" "$@" --input 0 --message-format json --package-review > "$tmp/results"
    jq -e --arg error "$expected" --arg maximum "$twice" \
        '.rows[0].signed_error == [$error] and .comparison.max_error == $maximum and
         .original.sources != .learned.sources and .original.review_digest != .learned.review_digest' "$tmp/results" >/dev/null
done
sh "$learn" "$big" --evaluate --item cost::distance --input "$center" > "$tmp/answer"
echo "cost::distance($center) = 0" | diff -u - "$tmp/answer"
echo 'Checked both saved learners, all 24 observations and the three wide objectives.'
