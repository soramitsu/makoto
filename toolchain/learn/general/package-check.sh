#!/bin/sh
# package-check.sh [TOOLS_DIR [MAKOTOC [PREBUILT_DYNAMIC_PARTS]]]
# Check that candidate selection respects the package's own tests and
# examples, even when every input satisfies the learned item's contract.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
MAKOTO_TOOLS=${1:-$root/target/toolchain}
export MAKOTO_TOOLS
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-general-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
finish() { for job in $jobs; do wait "$job"; done; jobs=''; }
jobs=''
LEARN_PARTS=$tmp/parts
export LEARN_PARTS
mkdir "$LEARN_PARTS"
for part in learn-publish link exam-input general-rows general-learn-input general-digests general-lookup; do
    sh "$here/../plane/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_PARTS/$part" "$part" &
    jobs="$jobs $!"
done
sh "$here/../plane/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_PARTS/general-messages" general-messages "$tmp/message-tests" &
jobs="$jobs $!"
if [ -z "${LEARN_REVIEW_TOOL:-}" ]; then
    LEARN_REVIEW_TOOL=$tmp/reviewer
    sh "$here/../review/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_REVIEW_TOOL" &
    jobs="$jobs $!"
fi
export LEARN_REVIEW_TOOL

mkdir -p "$tmp/original/src"
cp "$here/cases/Kamotsu.toml" "$tmp/original/"
cat > "$tmp/original/src/shades.mkt" <<'MKT'
pub fn preview(x: u8) -> u8 { if x == 9 { 1 } else { 0 } }
MKT
cat > "$tmp/original/src/shades.spec.mkt" <<'MKT'
pub fn preview(x: u8) -> u8
    ensures result <= 1;
example preview(9) admits 1;
example preview(9) forbids 2;
MKT
cp -R "$tmp/original" "$tmp/test"
cat >> "$tmp/test/src/shades.mkt" <<'MKT'
#[test]
fn unseen_value() { assert preview(9) == 1; }
MKT
# The unmodified function passes the test. The constant fit misses 9.
"$MAKOTO_TOOLS/makoto-package" source "$tmp/test" > "$tmp/source"
"$MAKOTO_TOOLS/makoto-checked" < "$tmp/source" > "$tmp/original.c"
"${CC:-cc}" -std=c11 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST \
    -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/original.c" -o "$tmp/tests"
"$tmp/tests"
cp -R "$tmp/original" "$tmp/example"
echo 'example preview(7) forbids 0;' >> "$tmp/example/src/shades.spec.mkt"
cp -R "$tmp/original" "$tmp/array"
echo 'pub fn pair(x: u8) -> [u8; 2] { [x, 0] }' >> "$tmp/array/src/shades.mkt"
cat >> "$tmp/array/src/shades.spec.mkt" <<'MKT'
pub fn pair(x: u8) -> [u8; 2]
    ensures result[0] == x;
example pair(3) forbids [3, 1];
MKT
# Both finalists satisfy this deliberately weak contract. Only the tree
# satisfies the additional test on the held-out input.
cp -R "$tmp/test" "$tmp/retry"
sed 's/result <= 1/result <= 255/;s/forbids 2/admits 2/' \
    "$tmp/test/src/shades.spec.mkt" > "$tmp/retry/src/shades.spec.mkt"
echo '[[0,0],[1,0]]' > "$tmp/table.json"
echo '[[0,0],[1,1]]' > "$tmp/retry.json"
finish
"$tmp/message-tests"
sh "$here/publication-check.sh" "$MAKOTO_TOOLS" "$LEARN_PARTS"

fit() {
    sh "$here/learn.sh" "$tmp/$1" --examples "$tmp/table.json" --architecture constant \
        --as shades::preview --out "$tmp/out-$1" > "$tmp/log-$1" 2> "$tmp/err-$1"
}
refusal() {
    rc=0
    fit "$1" || rc=$?
    [ "$rc" -eq 1 ]
    [ ! -s "$tmp/log-$1" ]
    [ ! -e "$tmp/out-$1" ] && [ ! -L "$tmp/out-$1" ] || exit 1
    grep -q 'Makoto runtime check failed' "$tmp/err-$1"
    grep -q 'a package test or example failed for shades::preview' "$tmp/err-$1"
}
fit original & jobs="$jobs $!"
for name in test example array; do
    refusal "$name" & jobs="$jobs $!"
done
sh "$here/learn.sh" "$tmp/retry" --examples "$tmp/retry.json" \
    --as shades::preview --out "$tmp/out-retry" & jobs="$jobs $!"
finish
cmp "$tmp/original/src/shades.spec.mkt" "$tmp/out-original/src/shades.spec.mkt"
grep -q '"check":{"inputs":256,"contract":true,' "$tmp/out-original/learn.json"
grep -q '"choice":2,"choices":2,' "$tmp/out-retry/learn.json"
grep -q 'fn unseen_value()' "$tmp/out-retry/src/shades.mkt"
echo 'Checked package tests, scalar and array proposals, candidate retry and refusals before publication.'

# The public command emits a single event. In particular, a failed attempt
# must not publish a directory or leak a successful learn record.
reject() {
    wanted=$1 code=$2
    shift 2
    rc=0
    sh "$here/learn.sh" "$@" --out "$tmp/refused" --message-format json > "$tmp/events" 2> "$tmp/err" || rc=$?
    if [ "$rc" -ne "$wanted" ] || [ -e "$tmp/refused" ] || [ -L "$tmp/refused" ]; then
        cat "$tmp/events" "$tmp/err" >&2
        echo "unexpected exit $rc or output for $*" >&2
        exit 1
    fi
    if [ -n "$code" ]; then
        jq -es --arg code "$code" 'length == 1 and .[0].kind == "diagnostic"
            and .[0].severity == "error" and .[0].code == $code and (.[0].message | length > 0)' "$tmp/events" >/dev/null
    fi
}
accept() {
    dest=$tmp/$1
    shift
    sh "$here/learn.sh" "$@" --out "$dest" --message-format json > "$tmp/events"
    jq -es --arg out "$dest" --slurpfile saved "$dest/learn.json" 'length == 1 and .[0].kind == "learn"
        and .[0].output == $out and .[0].report == $saved[0] and ($saved[0] | has("proof") | not)' "$tmp/events" >/dev/null
}

rows=$tmp/rows.json
printf '[[0,1],[1,2]]' > "$rows"
incompatible() {
    reject 2 '' --examples "$rows" --as model::predict --max-error 0 "$@"
}
incompatible --item model::original
incompatible --inputs "$rows"
incompatible --samples 32
incompatible --probes 2
incompatible --selection native
incompatible --prove-equivalent all
incompatible --keys "$rows"
incompatible --examples "$rows"
for data in '[]' '[[0,1],[0,1]]' '[[0,1],[2,3,1]]' '[[0,1],[1,2]]'; do
    printf '%s' "$data" > "$rows"
    reject 1 K0603 --examples "$rows" --as model::predict --max-error 0 --architecture constant
done

# An omitted name creates a default target once. A pin for that library
# cannot authorize a second public declaration, even with the same body.
printf '[[false,true],[true,false]]' > "$rows"
accept first --examples "$rows" --package-review
first=$tmp/first
jq -e '.as == "model::predict" and (has("input_sources") | not)' "$first/learn.json" >/dev/null
pin=$(jq -er .review_digest "$first/learn.json")
reject 1 K0603 "$first" --examples "$rows"
grep -q 'already exists' "$tmp/events"
reject 1 O0915 "$first" --item model::predict --max-error 0 --selection static --expect-review "$pin"
grep -q 'new declaration' "$tmp/events"
accept copy "$first" --item model::predict --max-error 0 --selection static --package-review
grep -Fq 'pub fn predict_learned(' "$tmp/copy/src/model.mkt"
jq -e --slurpfile input "$first/learn.json" '.review_digest != $input[0].review_digest and
    .input_sources == $input[0].output_sources' "$tmp/copy/learn.json" >/dev/null

# Original files and the two fitted bodies are independently hashed by
# review/reference-check.sh. Only the implementations may change here.
base=$root/examples/learn
accept tone "$base" --item tone::exact --as tone::preview --max-error 1 --compare --package-review
pin=$(jq -er .review_digest "$tmp/tone/learn.json")
[ "$pin" = sha256:592ba5619528dc72c9a71b0e7d5a95f763c5ccf37a0da9c14f7aea25076bc10b ]
accept 'both "fits"' "$tmp/tone" --item search::binary_search --as search::lookup --keys "$base/keys.json" --expect-review "$pin"
both=$dest
jq -e --slurpfile first "$tmp/tone/learn.json" '
    $first[0].input_sources == "sha256:ddd43d4413578e629fac534d3fe98a8feb8e09fe42920cb814572e0d0cf6a203" and
    .input_sources == $first[0].output_sources and .review_digest == $first[0].review_digest and
    .input_sources == "sha256:19474cfd387417f6220d6a6a1105df639632d89199dcaa6013eee6b97c2fd50d" and
    .output_sources == "sha256:cb36198e4017c80d5b7d51119a47900963ae1db2907a88a011f395dc0dea386a"' "$dest/learn.json" >/dev/null
cmp "$tmp/tone/src/tone.mkt" "$dest/src/tone.mkt"
cp -R "$tmp/tone" "$tmp/changed"
printf '\n// Edited companion.\n' >> "$tmp/changed/src/tone.spec.mkt"
reject 1 O0915 "$tmp/changed" --item search::binary_search --as search::lookup --keys "$base/keys.json" --expect-review "$pin"
grep -q 'original package' "$tmp/events"
reject 2 '' "$tmp/tone" --item tone::exact --expect-review "$pin" --expect-review "$pin"

mkdir -p "$tmp/tone/proofs/search"
printf '%s\n' '-- retained script' > "$tmp/tone/proofs/search/lookup.proof"
printf 'previous proof lock\n' > "$tmp/tone/Kamotsu.lock"
accept scripts "$tmp/tone" --item search::binary_search --as search::lookup --keys "$base/keys.json" --expect-review "$pin"
cmp "$tmp/tone/proofs/search/lookup.proof" "$tmp/scripts/proofs/search/lookup.proof"
[ ! -e "$tmp/scripts/Kamotsu.lock" ]
jq -e --arg pin "$pin" --slurpfile bare "$both/learn.json" '
    .review_digest == $pin and .input_sources != $bare[0].input_sources and
    .output_sources != $bare[0].output_sources' "$tmp/scripts/learn.json" >/dev/null
ln -s lookup.proof "$tmp/tone/proofs/search/binary_search.proof"
reject 1 K0603 "$tmp/tone" --item search::binary_search --as search::lookup --keys "$base/keys.json" --expect-review "$pin"
echo 'Checked review pins, source inventories, inferred names and structured messages.'
sh "$here/../dynamic/package-check.sh" "$@"
