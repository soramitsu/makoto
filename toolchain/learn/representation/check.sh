#!/bin/sh
# Check signed place inference separately, then link the fitter with
# anonymous teachers and with the locked wide-record packages.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
wide=$here/../memory/wide
MAKOTO_TOOLS=${1:-$host/../target/toolchain}
export MAKOTO_TOOLS
seed=$MAKOTO_TOOLS/makoto-seed
checked=$MAKOTO_TOOLS/makoto-checked
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-representation.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

compile() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O0 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@"
}
suite() {
    name=$1
    main=$2
    shift 2
    {
        for module do printf 'mod %s;\n' "$module"; done
        printf '%s\n' "$main"
    } > "$tmp/src/main.mkt"
    sh "$host/maintainer/reference-input.sh" "$tmp/src/main.mkt" "$tmp/$name" bytes -- "$@" > "$tmp/input"
    for compiler in "$seed" "$checked"; do
        "$compiler" < "$tmp/input" > "$tmp/suite.c"
        compile -DMAKOTO_TEST "$tmp/suite.c" -o "$tmp/test"
        "$tmp/test"
    done
}
mkdir "$tmp/src"
cp "$here"/*.mkt "$tmp/src/"
cp "$here/place_probes.mkt" "$tmp/src/probes.mkt"
suite signed 'fn main() {}' model oracle probes places place_checks
cp "$here/probes.mkt" "$tmp/src/probes.mkt"
suite fit 'fn main() uses alloc, io { truth::generate(); }' model oracle probes places expansion render tests truth
compile "$tmp/suite.c" -o "$tmp/generator"
"$tmp/generator" > "$tmp/lane-checks.mkt"
test "$(grep -c 'assert actual' "$tmp/lane-checks.mkt")" -eq 512
"$checked" < "$tmp/lane-checks.mkt" > "$tmp/lanes.c"
compile "$tmp/lanes.c" -o "$tmp/lanes"
"$tmp/lanes"
echo 'Replayed every three-input truth table on words and with a Boolean flag.'

unset MAKOTO_REPRESENTATION_CHECKED
REPRESENTATION_PARTS=$tmp/parts
export REPRESENTATION_PARTS
sh "$wide/build.sh" "$seed" "$REPRESENTATION_PARTS" representation
fixture() {
    mkdir -p "$tmp/$1/src"
    cp "$wide/cases/Kamotsu.toml" "$tmp/$1/"
    for ext in mkt spec.mkt; do cp "$2.$ext" "$tmp/$1/src/tone.$ext"; done
}
learn() {
    sh "$here/learn.sh" "$tmp/$1" --item "tone::$2" --as "tone::$3" \
        --samples "$4" --max-error 0 --out "$tmp/$5"
}
fixture controls "$wide/cases/controls"
learn controls combine alternate 512 masked
grep -Fxq '    if keep { (index & (!values[1])) } else { index }' "$tmp/masked/src/tone.mkt"
jq -e '.schema == "makoto-representation/1" and .validation.exact == 5120 and (has("proof")|not)
    and (.model | .family == "numeric-expansion" and .architecture == "learned"
        and .observations == 1878 and .additional_queries == 1366 and .active_columns == [0,2,4]
        and (.representation | [1,2,4,8,16,32,64,128] as $scales |
            .axes == [{column:0,scales:$scales},{column:2,scales:$scales},{column:4,scales:[1]}]
            and .intercept == "0" and (.terms | sort_by(.factors)) ==
                ([range(8) as $i | {coefficient:($scales[$i]|tostring),factors:[[0,$i]]},
                    {coefficient:(-($scales[$i])|tostring),factors:[[0,$i],[1,$i],[2,0]]}] | sort_by(.factors))))' \
    "$tmp/masked/learn.json" >/dev/null
# Only the first random holdout row exposes the incorrect constant fit.
if learn controls spike preview 128 missed > "$tmp/out" 2> "$tmp/err"; then exit 1; fi
test ! -e "$tmp/missed"
test ! -s "$tmp/out"
grep -Fxq 'wide record random_holdout row 0: teacher 1, model 0, emitted 0' "$tmp/err"

mkdir -p "$tmp/mixed/src"
cp "$wide/cases/Kamotsu.toml" "$tmp/mixed/"
cat > "$tmp/mixed/src/tone.mkt" <<'MKT'
pub fn value(x: u8, y: u8, z: u8) -> u16 {
    ((x % 3) as u16) * ((y / 10) as u16) + (z as u16)
}
pub fn preview(a: u8, b: u8, c: u8) -> u16 { 0u16 }
MKT
cat > "$tmp/mixed/src/tone.spec.mkt" <<'MKT'
pub fn value(x: u8, y: u8, z: u8) -> u16 ensures result <= 305;
pub fn preview(a: u8, b: u8, c: u8) -> u16 ensures result <= 305;
MKT
learn mixed value preview 128 arithmetic
jq -e '.validation.exact == 4736 and (.model.representation |
    [.axes[].scales] == [[1,3],[1,10],[1]] and (.terms | length) == 2)' "$tmp/arithmetic/learn.json" >/dev/null

fixture reading "$wide/cases/src/tone"
if [ -n "${MEMORY_ARRAY_TOOLS:-}" ]; then
    MAKOTO_REPRESENTATION_CHECKED=$MEMORY_ARRAY_TOOLS/checked
else
    sh "$host/maintainer/array-options/build.sh" "$seed" "$tmp/arrays" check
    MAKOTO_REPRESENTATION_CHECKED=$tmp/arrays/checked
fi
export MAKOTO_REPRESENTATION_CHECKED
learn reading exact preview 512 level
grep -Fxq '    r.signal.level' "$tmp/level/src/tone.mkt"
cmp "$tmp/reading/src/tone.spec.mkt" "$tmp/level/src/tone.spec.mkt"
jq -e '.validation.exact == 5120 and (.model |
    .active_columns == [29] and .active_features == ["r.signal.level"] and .input_bits == 386
    and .observations == (512+.additional_queries) and .representation == {
        axes:[{column:29,scales:[1]}],intercept:"0",terms:[{coefficient:"1",factors:[[0,0]]}]})' \
    "$tmp/level/learn.json" >/dev/null
echo 'Numeric expansion matched 14,976 package observations and rejected a missed holdout.'
