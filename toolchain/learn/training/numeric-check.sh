#!/bin/sh
# Test the package command with existing and generated numeric targets.
# NUMERIC_VERIFY names a complete kamotsu when KAMOTSU offers only learn.
# NUMERIC_TESTS=retry runs only the proof-driven retry and forced refusal.
# NUMERIC_TESTS=all adds chained, sampled, native and product fits.
set -eu
[ "$#" = 2 ] || { echo 'usage: numeric-check.sh SEED KAMOTSU' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
verify=$(absolute "${NUMERIC_VERIFY:-$2}")
suite=${NUMERIC_TESTS:-static}
case "$suite" in retry|static|all) ;; *) echo 'expected NUMERIC_TESTS=retry, static or all' >&2; exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-numeric-command.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work" "$tmp/rejected"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
cd "$root"
sh toolchain/build-tool.sh "$seed" "$here/ltrain_numeric_test.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json "$here/ltrain_messages"
cd "$tmp"
mkdir tone general
cp -R "$root/examples/learn/Kamotsu.toml" "$root/examples/learn/src" tone/
cp -R "$root/examples/learn-general/Kamotsu.toml" "$root/examples/learn-general/src" general/
mkdir -p single/src
cat >single/Kamotsu.toml <<'END'
[package]
name = "single"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["scale"]
END
printf 'pub fn twice(x: u8) -> u16 ensures result == 2 * x;\n' >single/src/scale.spec.mkt
cat >single/src/scale.mkt <<'END'
pub fn twice(x: u8) -> u16 { 2 * (x as u16) }
example twice(42) admits 84;
example twice(3) forbids 7;
END
cp -R tone channel
cat >channel/src/tone.spec.mkt <<'END'
pub fn convert(raw: u16) -> u8 ensures result == (raw as int) / 300;
pub fn fast(pixel: u16) -> u8 ensures result == (pixel as int) / 300;
example convert(299) admits 0;
example convert(300) forbids 0;
example fast(300) admits 1;
example fast(299) forbids 1;
END
cat >channel/src/tone.mkt <<'END'
pub fn convert(raw: u16) -> u8 { (raw / 300) as u8 }
pub fn fast(pixel: u16) -> u8 { convert(pixel) }
END
cp -R tone unproved
[ "$(grep -Fc '+ 128' tone/src/tone.mkt)" = 1 ]
sed 's/+ 128/+ 127/' tone/src/tone.mkt >unproved/src/tone.mkt
cp -R tone strict
awk '
    $0 == "    ensures result <= level(x as int) + 1" { first++; at = NR }
    $0 == "    ensures level(x as int) <= result + 1;" { second++; if (NR != at+1) exit 1 }
    $0 == "example preview(129) admits 0;" { example++ }
    END { if (first != 1 || second != 1 || example != 1) exit 1 }
' tone/src/tone.spec.mkt
sed -e 's/ensures result <= level(x as int) + 1/ensures result == level(x as int);/' \
    -e '/ensures level(x as int) <= result + 1;/d' \
    -e 's/preview(129) admits 0/preview(129) forbids 0/' tone/src/tone.spec.mkt >strict/src/tone.spec.mkt
mkdir before
cp -R tone general unproved strict single before/

fail() { echo "$*" >&2; exit 1; }
failed() { cat events log >&2; fail "learn exited $rc for $input -> $output"; }
hash() { if command -v sha256sum >/dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
digest() { [ "$(hash "$1")" = "$2" ] || fail "unexpected digest of $1"; }
learn() { # PACKAGE OUTPUT OPTIONS ...
    input=$tmp/$1; output=$tmp/$2; shift 2
    rc=0
    "$driver" --package "$input" --message-format json learn "$@" --out "$output" >events 2>log || rc=$?
}
reject() { # PACKAGE DIAGNOSTIC OPTIONS ...
    package=$1; code=$2; shift 2
    learn "$package" rejected/out "$@"
    [ "$rc" = 1 ] && "$tmp/check" refused events "$code" || failed
    [ -d rejected ] && [ ! -L rejected ] || fail 'refused learn changed the destination parent'
    find rejected -mindepth 1 -print >leftovers
    [ ! -s leftovers ] || fail 'refused learn left a staging or published path'
    diff -r "before/$package" "$package"
}
unproved() { # PACKAGE OBLIGATION OPTIONS ...
    source_pkg=$1; obligation=$2; shift 2
    reject "$source_pkg" K0208 "$@"
    "$tmp/check" refused events K0201 "$obligation" || failed
}
checked() {
    "$verify" --package "$1" check >replay 2>&1 || { cat replay >&2; exit 1; }
    grep -Fq "proof replay accepted all $2 obligations" replay || { cat replay >&2; exit 1; }
}
tested() {
    "$verify" --package "$1" test >tests 2>&1 || { cat tests >&2; exit 1; }
    grep -Fq "$2 of $2 tests and examples passed" tests || { cat tests >&2; exit 1; }
}
# Digests are of the emitted modules from revision 48cecfbf. A generated
# target must append in both files and keep the original source intact.
published() { # CASE ITEM TARGET FAMILY INPUTS EXACT GOALS BODY_HASH [SPEC_HASH]
    [ "$rc" = 0 ] || failed
    "$tmp/check" "$1" events "$output" "$2" "$3" "$4" "$5" "$6" "$7" || failed
    module=${3%%::*}
    body=src/$module.mkt
    spec=src/$module.spec.mkt
    cmp "$input/Kamotsu.toml" "$output/Kamotsu.toml"
    for file in "$input"/src/*.mkt; do
        path=src/${file##*/}
        if [ "$path" = "$body" ]; then digest "$output/$path" "$8"
        elif [ "$path" = "$spec" ] && [ "$#" = 9 ]; then digest "$output/$path" "$9"
        else cmp "$file" "$output/$path"; fi
    done
    if [ "$#" = 9 ]; then
        for path in "$body" "$spec"; do
            head -c "$(wc -c < "$input/$path" | tr -d ' ')" "$output/$path" | cmp - "$input/$path"
            grep -Fq "pub fn ${3#*::}(" "$output/$path"
        done
        if grep -Fq 'unreachable' "$output/$body"; then fail "unfinished target $3"; fi
    fi
    checked "$output" "$7"
}

# A constant within the budget still violates the postconditions. The
# current search has to reject four candidates before proving rank four.
learn general retry --item exposure::band --as exposure::preview --max-error 3 --selection static
published retry exposure::band exposure::preview tree 256 256 112 6dc1870e0c26da54013385dea90ecea2229c91cc51800c5adb96ec524a032482
unproved general exposure::preview#s1.postcondition.1 --item exposure::band --as exposure::preview \
    --max-error 3 --selection static --architecture constant
if [ "$suite" = retry ]; then
    diff -r before/general general
    echo 'Learn numeric command checks passed (retry)'
    exit 0
fi

# Both bodies, with their proof counts, are recorded as gr-two in
# structured_command/cases/recorded.txt. The samples here are generated.
graph_result() { # PACKAGE SELECTION OBLIGATIONS BODY_HASH
    report=$1/learn.json
    grep -Fq '"architecture": "gnn"' "$report" &&
        grep -Fq "\"selection\": \"$2\"" "$report" &&
        grep -Fq '"selected_attempt": 0,' "$report" || fail "unexpected graph selection in $report"
    digest "$1/src/paths.mkt" "$4"
    cmp graph/src/paths.spec.mkt "$1/src/paths.spec.mkt"
    checked "$1" "$3"
    tested "$1" 8
}
mkdir graph
cp -R "$root/examples/learn-graph/Kamotsu.toml" "$root/examples/learn-graph/src" graph/
cp -R graph before/
set -- --item paths::signal --as paths::preview --max-error 0 --samples 8

# Equal timings select the first proved native variant. Only the timing
# command sees the compiler stand-in. Both packages replay independently.
(
    mkdir graph-bin graph-capture
    cp "$here/../benchmark_command/tests/clang" graph-bin/clang
    chmod +x graph-bin/clang
    cat >graph-times <<'END'
#!/bin/sh
echo "1024 17 0 0"
i=0
while [ "$i" -lt 16 ]; do echo "2000000 2000000"; i=$((i+1)); done
END
    export LEARN_CAPTURE="$tmp/graph-capture" LEARN_TIMES="$tmp/graph-times" PATH="$tmp/graph-bin:$PATH"
    learn graph graph-gather "$@" --selection native --architecture gnn
    [ "$rc" = 0 ] && [ "$(grep -Fc '"accepted": true' "$output/learn.json")" = 2 ] &&
        grep -Fq '"optimization": "small-graph-gather"' "$output/learn.json" || failed
    [ -s graph-capture/0/args ] && [ -s graph-capture/1/args ] && [ ! -e graph-capture/2 ] || failed
)
graph_result graph-gather native 217 2078657b2eb483f3c23b93fdb8f4096b5a252f6305535950d7a62cbdd7a30d5a

set -- "$@" --selection static
learn graph graph-fit "$@" --architecture gnn
[ "$rc" = 0 ] && [ "$(grep -Fc '"optimization":' "$output/learn.json")" = 1 ] &&
    grep -Fq '"optimization": null' "$output/learn.json" || failed
graph_result graph-fit static 169 689dd01e05a6e0ab7dbccdabd45e509a3dd0c16d0b658debfa4c3df76dce30eb

# Explicit bit trees and discovery use the wide learner. Its inputs must
# have a fixed layout, even when a graph learner can handle the slices.
reason='unsupported wide record input type Slice(Int(U8))'
reject graph K0603 "$@" --architecture bit-tree
"$tmp/check" refused events K0603 "$reason" || failed
reject graph K0603 "$@" --discover
"$tmp/check" refused events K0603 "$reason" || failed

learn general named --item calibration::corrected --max-error 1 --selection static --as calibration::fresh
published named calibration::corrected calibration::fresh affine 256 128 118 \
    1badab4f9029450cdf63ee4dc82fc3e57a06af4ab848dbf7ee3683c8093063c3 0dc25842a376505d20e02e7be5c325ea99cfeb1fea5ef5096efcb840a668f2d9
learn general default --item contrast::distance --max-error 0 --selection static --samples 32
published default contrast::distance contrast::distance_learned relu 32 32 125 \
    3e5dc5e6a116415eb0a2c6a84816f4b33f556e1ce0745e839a6a57db8fda263e b63386bd6ab03062123d4261b0f57d36252a9870692c765291c7c949baa1c2f0

learn single single/generated --item scale::twice --selection static --max-error 0
published teacher scale::twice scale::twice_learned affine 256 256 15 \
    f8447549374bedef6a9518a5cd75a8ef43fcc46fe562a028e819af452b901551 9baba24263df14a84c91601cb7f0bac5a3374a43bc24b5bdaa09624ccddde9e5
grep -Fq 'example twice_learned(42) admits 84;' "$output/src/scale.mkt"
grep -Fq 'example twice_learned(3) forbids 7;' "$output/src/scale.mkt"
"$verify" --package "$output" test --native >native 2>&1 || { cat native >&2; exit 1; }
grep -Fq '4 agree with the interpreter, 0 disagree, 0 not run natively' native || { cat native >&2; exit 1; }
mv single/generated teacher

tone_fit() {
    learn tone "$1" --item tone::exact --as tone::preview --max-error 1 --architecture auto --optimize "$1" --selection static
}
tone_fit accuracy
published accuracy tone::exact tone::preview affine 65536 65536 93 3290bb369f3fde6530a9a73200ef95eb569b6e8ca229cbe669161c739b177e27
tone_fit latency
published latency tone::exact tone::preview unsigned-scale 65536 49280 89 73229e5c0041b49370c3846971762e4e2425d7f382cbdd986f710984bc837fcf
reject tone K0603 --item tone::exact --as tone::preview --max-error 0
reject tone O0915 --item tone::exact --as tone::preview --max-error 1 \
    --expect-review sha256:0000000000000000000000000000000000000000000000000000000000000000
for protected in Kamotsu.lock src/app.mkt proofs/child Kotowari.toml; do
    learn tone "tone/$protected" --item tone::exact --as tone::preview --max-error 1
    [ "$rc" = 1 ] && "$tmp/check" refused events K0603 || failed
    diff -r before/tone tone
done
checked "$tmp/tone" 87
for item in tone::missing search::binary_search; do
    reject tone K0603 --item "$item" --as tone::preview --max-error 1
done
unproved unproved tone::exact#s4.postcondition.1 --item tone::exact --as tone::preview --max-error 1
checked "$tmp/strict" 86
unproved strict tone::preview#s2.postcondition.1 --item tone::exact --as tone::preview --max-error 1

if [ "$suite" = all ]; then
    # No explicit destination or selection. Preserve the teacher parameter
    # raw and use pixel in the replacement.
    input=$tmp/channel
    output=$input/target/learn/tone-fast
    rc=0
    "$driver" --package "$input" --message-format json learn --item tone::convert --as tone::fast \
        --max-error 0 >events 2>log || rc=$?
    published channel tone::convert tone::fast unsigned-scale 65536 65536 77 b6909aca4f079790c92299ac4aaa85005a90c990ec623a3d39964be4d7340ea1
    grep -Fq 'pixel / 300' "$output/src/tone.mkt"
    "$verify" --package "$input" check

    chain() {
        learn "$1" "$2" --item "$2::$3" --as "$2::preview" --max-error "$4" --architecture auto --selection static
        published "$2" "$2::$3" "$2::preview" "$5" "$6" "$7" "$8" "$9"
    }
    chain general exposure band 0 tree 256 256 112 6dc1870e0c26da54013385dea90ecea2229c91cc51800c5adb96ec524a032482
    chain exposure contrast distance 0 relu 65536 65536 121 ac37bd4e2c711b35357576757d887180d557033efc6a657b1a4016ab84ca93c6
    chain contrast meter score 0 affine 65536 65536 128 e43481ec18c1a53aa3eed3a67f55b7dbd5b7c84ec481a2e0e7121e67c3a1a627
    chain meter calibration corrected 1 affine 256 128 132 ce5e61fc972c40aae551da7e504b16a48fb35e8740140d24dda3cd38dba032f4
    "$verify" --package "$output" fmt --check
    tested "$output" 31

    for invalid in '[]' '[[1,2],[1,2]]' '[[1,2],[3,256]]' '[[1],[2]]' '[[0,1],[2,-1]]'; do
        printf '%s' "$invalid" > rows.json
        reject general K0603 --item contrast::distance --as contrast::preview --max-error 0 --inputs "$tmp/rows.json"
    done
    printf '%s' '[[0,0],[1,0],[2,1],[255,128]]' > rows.json
    unproved general contrast::preview#s8.postcondition.2 --item contrast::distance --as contrast::preview \
        --max-error 0 --inputs "$tmp/rows.json" --architecture affine
    printf '%s' '[[0,0],[1,0],[2,1],[255,128],[128,255],[0,255],[128,128],[255,255],[17,71],[3,1]]' > rows.json
    learn general provided --item contrast::distance --as contrast::preview --max-error 0 --inputs "$tmp/rows.json" --architecture relu
    published provided contrast::distance contrast::preview relu 10 10 117 ac37bd4e2c711b35357576757d887180d557033efc6a657b1a4016ab84ca93c6

cp -R tone pair
cat >pair/src/tone.spec.mkt <<'END'
#[derive(Copy)]
pub struct Pair {
    pub coords: [i8; 2],
    pub active: bool,
}

pub fn original(p: &Pair) -> Pair
    ensures result.coords[0] == p.coords[1]
    ensures result.coords[1] == p.coords[0]
    ensures result.active == p.active;

pub fn fast(p: &Pair) -> Pair
    ensures result.coords[0] == p.coords[1]
    ensures result.coords[1] == p.coords[0]
    ensures result.active == p.active;

example original(Pair { coords: [2, 4], active: true }) admits Pair { coords: [4, 2], active: true };
example original(Pair { coords: [2, 4], active: false }) forbids Pair { coords: [2, 4], active: false };
example fast(Pair { coords: [2, 4], active: true }) admits Pair { coords: [4, 2], active: true };
example fast(Pair { coords: [2, 4], active: false }) forbids Pair { coords: [2, 4], active: false };
END
cat >pair/src/tone.mkt <<'END'
pub fn original(p: &Pair) -> Pair {
    Pair { coords: [p.coords[1], p.coords[0]], active: p.active }
}

pub fn fast(p: &Pair) -> Pair {
    original(&p)
}
END
    cp -R pair before/
    reject pair K0603 --item tone::original --as tone::fast --max-error 0
    for dest in product again; do
        learn pair "$dest" --item tone::original --as tone::fast --max-error 0 --samples 128 --optimize size
        published product tone::original tone::fast product 128 128 91 0f17802668f416371df25f45acb2a6c4e157cbafca91b0a85fee3e8115e38fe8
    done
    cmp product/learn.json again/learn.json
    cmp product/src/tone.mkt again/src/tone.mkt
    tested "$tmp/product" 15
    diff -r before/pair pair
fi
for package in tone general unproved strict single; do diff -r "before/$package" "$package"; done
echo "Learn numeric command checks passed ($suite)"
