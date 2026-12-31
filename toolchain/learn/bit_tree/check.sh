#!/bin/sh
# The scalar oracle is compiled only into the test program.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
wide=$here/../memory/wide
MAKOTO_TOOLS=${1:-$host/../target/toolchain}
export MAKOTO_TOOLS
seed=$MAKOTO_TOOLS/makoto-seed
checked=$MAKOTO_TOOLS/makoto-checked
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bit-tree.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$host/maintainer/reference-input.sh" "$here/tests.mkt" "$tmp/src" \
    bytes -- forest render reference > "$tmp/tests"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/tests" > "$tmp/tests.c"
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST \
        -Werror=return-type -Werror=incompatible-pointer-types "$@" "$tmp/tests.c" -o "$tmp/test"
    "$tmp/test"
done

unset MAKOTO_BIT_TREE_CHECKED
BIT_TREE_PARTS=$tmp/parts
export BIT_TREE_PARTS
sh "$wide/build.sh" "$seed" "$BIT_TREE_PARTS" bit-tree
learn() {
    sh "$here/learn.sh" "$tmp/$1" --item "tone::$2" --as "tone::$3" \
        --samples "$4" --max-error 0 --out "$tmp/$5"
}
reject() {
    if learn "$@" > "$tmp/out" 2> "$tmp/err"; then
        echo "accepted $5" >&2
        exit 1
    fi
    test ! -e "$tmp/$5"
    test ! -s "$tmp/out"
    test -s "$tmp/err"
}
fixture() {
    mkdir -p "$tmp/$1/src"
    cp "$wide/cases/Kamotsu.toml" "$tmp/$1/"
    cp "$2.mkt" "$tmp/$1/src/tone.mkt"
    cp "$2.spec.mkt" "$tmp/$1/src/tone.spec.mkt"
}
fixture controls "$wide/cases/controls"
fixture channels "$wide/cases/channels"
fixture ends "$here/ends"
if sh "$here/learn.sh" "$tmp/ends" --item tone::ends --as tone::mix \
    --max-error 0 --out "$tmp/missing" > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
grep -Fq -- '--samples' "$tmp/err"
test ! -e "$tmp/missing" && test ! -s "$tmp/out"
reject ends ends mix 65537 excessive
reject ends ends mix 1 insufficient
reject ends ends ends 128 same
learn controls combine alternate 512 combined
grep -Fxq '    if keep { (index & (!values[1])) } else { index }' "$tmp/combined/src/tone.mkt"
jq -e '.schema == "makoto-bit-tree/1" and .item == "tone::combine" and .as == "tone::alternate"
    and .selection == "static" and .model.active_columns == [0,2,4]
    and .model.active_features == ["index","values[1]","keep"] and .model.used_bits == 17
    and .model.input_bits == 33 and .validation.exact == 5120' "$tmp/combined/learn.json" >/dev/null
cmp "$tmp/controls/src/tone.mkt" "$wide/cases/controls.mkt"
learn ends ends mix 128 mixed
jq -e '.validation.exact == 4736 and .model.used_bits == 2 and .model.trees ==
    ([{"bit":63,"column":0,"high":true,"low":false}] + [range(62) | false] +
     [{"bit":0,"column":1,"high":true,"low":false}])' "$tmp/mixed/learn.json" >/dev/null

reject channels limited preview 128 precondition
reject channels channel wrong 128 mismatch
reject controls dependent preview 128 indirect
grep -q 'matching, unrestricted' "$tmp/err"
reject controls spike preview 128 missed
grep -Fxq 'wide record random_holdout row 0: teacher 1, model 0, emitted 0' "$tmp/err"
cp -R "$tmp/controls" "$tmp/bad-example"
sed 's/forbids 1;/forbids 0;/' "$wide/cases/controls.spec.mkt" > "$tmp/bad-example/src/tone.spec.mkt"
reject bad-example combine alternate 512 contradicted
grep -Fxq 'Makoto runtime check failed' "$tmp/err"
ln -s "$tmp/combined" "$tmp/controls/src/link"
reject controls combine alternate 512 linked
grep -q 'refusing links' "$tmp/err"
if learn ends ends mix 128 mixed 2> "$tmp/err"; then exit 1; fi
grep -q 'refusing to replace' "$tmp/err"

# Both Reading cases must preserve the memory learner's three panels.
# Each output bit must select just the corresponding bit in one column.
reading() {
    learn reading "$1" "$2" 512 "$3"
    cmp "$tmp/reading/src/tone.spec.mkt" "$tmp/$3/src/tone.spec.mkt"
    cmp "$tmp/reading/Kamotsu.toml" "$tmp/$3/Kamotsu.toml"
    jq -e --argjson c "$4" --arg name "$5" '
        .model == {
            active_columns:[$c], active_features:[$name], architecture:"bit-tree",
            family:"bit-tree", input_bits:386, max_error:0, observations:512,
            output_bits:32, scalar_coordinates:31, training_rows:512,
            trees:[range(32) | {bit:., column:$c, high:true, low:false}], used_bits:32
        } and (.validation | .exact == 5120 and .inputs == 5120 and .exhaustive == false
            and .max_error == 0 and .total_error == 0
            and .training.inputs == 512 and .training.exact == 512
            and .random_holdout.inputs == 4096 and .random_holdout.exact == 4096
            and .boundary_holdout.inputs == 512 and .boundary_holdout.exact == 512
            and .training.rows_digest == "sha256:57312da7e4c22818c7574ccdb5ab043ac0321b8aa1e9e499dcd39993a369997b"
            and .random_holdout.rows_digest == "sha256:35ece3f2b6660f2223ac33b336321ba35408b38100d1224a3159486ede424d46"
            and .boundary_holdout.rows_digest == "sha256:8bfc3e80b3c0434bedbd439019ec4ef4142a7c212dbcff95bf2ce1dc220b572b")' \
        "$tmp/$3/learn.json" >/dev/null
}
fixture reading "$wide/cases/src/tone"
if [ -n "${MEMORY_ARRAY_TOOLS:-}" ]; then
    MAKOTO_BIT_TREE_CHECKED=$MEMORY_ARRAY_TOOLS/checked
else
    sh "$host/maintainer/array-options/build.sh" "$seed" "$tmp/arrays" check
    MAKOTO_BIT_TREE_CHECKED=$tmp/arrays/checked
fi
export MAKOTO_BIT_TREE_CHECKED
reading exact preview level 29 r.signal.level
grep -Fxq '    r.signal.level' "$tmp/level/src/tone.mkt"
if sed -n '/pub fn preview/,$p' "$tmp/level/src/tone.mkt" | grep -Fq 'exact('; then exit 1; fi
cat "$wide/cases/payload.mkt" >> "$tmp/reading/src/tone.mkt"
cat "$wide/cases/payload.spec.mkt" >> "$tmp/reading/src/tone.spec.mkt"
reading payload projected history 28 'r.history.value[1]'
grep -Fq 'match r.history' "$tmp/history/src/tone.mkt"
echo 'Bit trees matched the independent fitter and all 20,096 package observations.'

# The other two learners share the layout, optional fields and held-out panels.
# Reuse the checked compiler that just handled the Reading fixture.
MEMORY_ARRAY_TOOLS=$(dirname "$MAKOTO_BIT_TREE_CHECKED") \
    sh "$here/../discover/check.sh" "$MAKOTO_TOOLS"
MEMORY_ARRAY_TOOLS=$(dirname "$MAKOTO_BIT_TREE_CHECKED") \
    sh "$here/../representation/check.sh" "$MAKOTO_TOOLS"
