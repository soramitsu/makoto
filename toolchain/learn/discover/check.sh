#!/bin/sh
# Refit the local maps, exercise the generated expressions independently,
# then compare package results on training, random and boundary inputs.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
wide=$here/../memory/wide
MAKOTO_TOOLS=${1:-$host/../target/toolchain}
export MAKOTO_TOOLS
seed=$MAKOTO_TOOLS/makoto-seed
checked=$MAKOTO_TOOLS/makoto-checked
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-discover-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

compile() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@"
}
mkdir "$tmp/src"
cp "$here/../bit_tree/forest.mkt" "$here/tests.mkt" "$here/support.mkt" "$here/factor.mkt" \
    "$here/graph.mkt" "$here/render.mkt" "$tmp/src/"
sh "$host/maintainer/reference-input.sh" "$tmp/src/tests.mkt" "$tmp/modules" \
    bytes -- forest support factor graph render > "$tmp/input"
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/suite.c"
    compile -DMAKOTO_TEST "$tmp/suite.c" -o "$tmp/test"
    "$tmp/test"
done
compile "$tmp/suite.c" -o "$tmp/generator"
"$tmp/generator" > "$tmp/functions.mkt"
test "$(grep -c '^fn truth_' "$tmp/functions.mkt")" -eq 256
"$checked" < "$tmp/functions.mkt" > "$tmp/replay.c"
compile "$tmp/replay.c" -o "$tmp/replay"
"$tmp/replay"
echo 'Replayed 256 generated truth tables on all 256 byte inputs.'

unset MAKOTO_DISCOVER_CHECKED
DISCOVER_PARTS=$tmp/parts
export DISCOVER_PARTS
sh "$wide/build.sh" "$seed" "$DISCOVER_PARTS" discover
fixture() {
    mkdir -p "$tmp/$1/src"
    cp "$wide/cases/Kamotsu.toml" "$tmp/$1/"
    for ext in mkt spec.mkt; do cp "$2.$ext" "$tmp/$1/src/tone.$ext"; done
}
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
fixture controls "$wide/cases/controls"
fixture channels "$wide/cases/channels"
# The first three Boolean pairs are 11, 10, 00. Neither bit alone
# explains the labels, and inferring 01 would require an unseen cell.
mkdir -p "$tmp/gap/src"
cp "$wide/cases/Kamotsu.toml" "$tmp/gap/"
cat > "$tmp/gap/src/tone.mkt" <<'MKT'
pub fn different(a: bool, b: bool) -> u8 { if a != b { 1u8 } else { 0u8 } }
pub fn preview(a: bool, b: bool) -> u8 { 0u8 }
MKT
cat > "$tmp/gap/src/tone.spec.mkt" <<'MKT'
pub fn different(a: bool, b: bool) -> u8 ensures result <= 1;
pub fn preview(a: bool, b: bool) -> u8 ensures result <= 1;
MKT
reject gap different preview 3 incomplete
grep -Fxq 'incomplete coverage of discovered parent assignments' "$tmp/err"
mkdir -p "$tmp/controls/proofs/tone"
printf '%s\n' '-- retained input' > "$tmp/controls/proofs/tone/alternate.proof"
printf '%s\n' '# use the package defaults' > "$tmp/controls/Kotowari.toml"
printf '%s\n' 'previous implementation' > "$tmp/controls/Kamotsu.lock"
learn controls combine alternate 512 combined
cmp "$tmp/controls/src/tone.mkt" "$wide/cases/controls.mkt"
cmp "$tmp/controls/src/tone.spec.mkt" "$tmp/combined/src/tone.spec.mkt"
cmp "$tmp/controls/Kotowari.toml" "$tmp/combined/Kotowari.toml"
cmp "$tmp/controls/proofs/tone/alternate.proof" "$tmp/combined/proofs/tone/alternate.proof"
test ! -e "$tmp/combined/Kamotsu.lock"
grep -Fxq '    if keep { (index & (!values[1])) } else { index }' "$tmp/combined/src/tone.mkt"
# In each lane the first gate combines the mask bit and the shared flag.
# The second clears the input where the first gate is true.
jq -e '.schema == "makoto-discover/1" and .item == "tone::combine" and .as == "tone::alternate"
    and .selection == "static" and .validation.exact == 5120 and (has("proof")|not)
    and .model == {
        active_columns:[0,2,4], active_features:["index","values[1]","keep"],
        architecture:"discovered", family:"graph", used_bits:17, input_bits:33,
        output_bits:8, scalar_coordinates:5, max_error:0, observations:512, training_rows:512,
        graph:{
            depth:2, parent_counts:[range(8)|3],
            tables:[[false,false,false,true],[false,true,false,false]],
            nodes:[range(8) as $i |
                {pins:[{bit:$i,column:2},{bit:0,column:4}],table:0},
                {pins:[{bit:$i,column:0},{node:(2*$i)}],table:1}],
            outputs:[range(8)|{node:(2*. + 1)}]
        }
    }' "$tmp/combined/learn.json" >/dev/null

learn channels channel preview 128 channel-fit
jq -e '.model.active_features == ["r.channels[16]"] and .model.active_columns == [19]
    and .model.scalar_coordinates == 20 and .validation.exact == 4736 and .model.graph.nodes == []
    and .model.graph.outputs == [range(8)|{bit:.,column:19}]' "$tmp/channel-fit/learn.json" >/dev/null
learn channels history preview 128 history-fit
grep -Fq 'match r.history' "$tmp/history-fit/src/tone.mkt"
jq -e --slurpfile prior "$tmp/channel-fit/learn.json" '
    .validation == $prior[0].validation and .model.graph.nodes == []
    and .model.graph.outputs == [range(8)|{bit:.,column:2}]' "$tmp/history-fit/learn.json" >/dev/null
reject controls spike preview 128 missed
grep -Fxq 'wide record random_holdout row 0: teacher 1, model 0, emitted 0' "$tmp/err"
reject channels limited preview 128 precondition
reject controls dependent preview 128 indirect
reject channels channel preview 65537 excessive
cp -R "$tmp/controls" "$tmp/bad-example"
sed 's/forbids 1;/forbids 0;/' "$wide/cases/controls.spec.mkt" > "$tmp/bad-example/src/tone.spec.mkt"
reject bad-example combine alternate 512 contradicted
grep -Fxq 'Makoto runtime check failed' "$tmp/err"
ln -s alternate.proof "$tmp/controls/proofs/tone/combine.proof"
reject controls combine alternate 512 linked
grep -Fq 'refusing links' "$tmp/err"
ln -s absent "$tmp/channels/Kotowari.toml"
reject channels channel preview 128 policy
grep -Fq 'regular package policy' "$tmp/err"
touch "$tmp/channels/Kamotsu.sources.lock"
reject channels channel preview 128 sources
grep -Fq 'pinned sources' "$tmp/err"

fixture reading "$wide/cases/src/tone"
if [ -n "${MEMORY_ARRAY_TOOLS:-}" ]; then
    MAKOTO_DISCOVER_CHECKED=$MEMORY_ARRAY_TOOLS/checked
else
    sh "$host/maintainer/array-options/build.sh" "$seed" "$tmp/arrays" check
    MAKOTO_DISCOVER_CHECKED=$tmp/arrays/checked
fi
export MAKOTO_DISCOVER_CHECKED
learn reading exact preview 512 level
cmp "$tmp/reading/src/tone.spec.mkt" "$tmp/level/src/tone.spec.mkt"
cmp "$tmp/reading/Kamotsu.toml" "$tmp/level/Kamotsu.toml"
grep -Fxq '    r.signal.level' "$tmp/level/src/tone.mkt"
if sed -n '/pub fn preview/,$p' "$tmp/level/src/tone.mkt" | grep -Fq 'exact('; then exit 1; fi
jq -e '.model == {
    active_columns:[29], active_features:["r.signal.level"], architecture:"discovered",
    family:"graph", input_bits:386, max_error:0, observations:512, output_bits:32,
    scalar_coordinates:31, training_rows:512, used_bits:32,
    graph:{depth:0, tables:[], nodes:[], outputs:[range(32)|{bit:.,column:29}], parent_counts:[range(32)|1]}
} and (.validation | .inputs == 5120 and .exact == .inputs and .max_error == 0
    and .training.exact == 512 and .random_holdout.exact == 4096 and .boundary_holdout.exact == 512
    and .training.rows_digest == "sha256:57312da7e4c22818c7574ccdb5ab043ac0321b8aa1e9e499dcd39993a369997b"
    and .random_holdout.rows_digest == "sha256:35ece3f2b6660f2223ac33b336321ba35408b38100d1224a3159486ede424d46"
    and .boundary_holdout.rows_digest == "sha256:8bfc3e80b3c0434bedbd439019ec4ef4142a7c212dbcff95bf2ce1dc220b572b")' \
    "$tmp/level/learn.json" >/dev/null
echo 'Discovery graphs matched 19,712 package observations. All refusal checks passed.'
