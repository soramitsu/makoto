#!/bin/sh
# Exercise learn through its public command line. With a learn-only driver
# set LOOKUP_VERIFY to a complete installation's kamotsu for check and test.
# LOOKUP_TESTS=native also times lookup. Use all to include tone composition.
set -eu
[ "$#" = 2 ] || { echo 'usage: lookup-check.sh SEED KAMOTSU' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
verify=$(absolute "${LOOKUP_VERIFY:-$2}")
suite=${LOOKUP_TESTS:-static}
case "$suite" in static|native|all) ;; *) echo 'expected LOOKUP_TESTS=static, native or all' >&2; exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-lookup-command.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work" "$tmp/input" "$tmp/rejected"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
cd "$here/../../.."
sh toolchain/build-tool.sh "$seed" "$here/ltrain_lookup_test.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_parse float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json "$here/ltrain_messages" "$here/ltrain_timings"
cp -R examples/learn/Kamotsu.toml examples/learn/src "$tmp/input/"
cp examples/learn/keys.json "$tmp/example.json"
cd "$tmp"
cp -R input original
(cd input && { find . -print; echo ./learn.json; } | sort) > expected-files
printf '%s' '[9,10,20,20,40]' > duplicate.json
printf '%s' '[12,13,26,39,52,65,78,91,104,117,130,143,156,169,182,195,208,221,234,247,260,273,286,299,312,325,338,351,364,377,390,403]' > stride.json
mkdir keys
cp example.json duplicate.json stride.json keys/
teacher=search::binary_search
target=search::lookup
pin=sha256:592ba5619528dc72c9a71b0e7d5a95f763c5ccf37a0da9c14f7aea25076bc10b
fail() { echo "$*" >&2; exit 1; }
hash() { if command -v sha256sum >/dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
digest() { [ "$(hash "$1")" = "$2" ] || fail "unexpected digest of $1"; }
learn() { # INPUT OUTPUT OPTIONS ...
    input=$1; output=$2; shift 2
    rc=0
    "$driver" --package "$input" --message-format json learn "$@" --out "$output" > events 2> log || rc=$?
}
failed() { cat events log >&2; fail "learn exited $rc for $*"; }
reject() { # STATUS CODE OUTPUT OPTIONS ...
    expected=$1; code=$2; dest=$3; shift 3
    learn "$tmp/original" "$dest" "$@"
    [ "$rc" = "$expected" ] || failed "$@"
    if [ "$expected" = 2 ]; then
        grep -Fq "$code" log || failed "$@"
    else
        "$tmp/check" refused events "$code" || failed "$@"
    fi
    if grep -Fq '"kind":"learn"' events; then failed "$@"; fi
}
empty_parent() {
    [ -d rejected ] && [ ! -L rejected ] || fail 'refused learn changed the destination parent'
    find rejected -mindepth 1 -print >leftovers
    [ ! -s leftovers ] || fail 'refused learn left a staging or published path'
}
refuse() {
    status=$1; diagnostic=$2; shift 2
    reject "$status" "$diagnostic" "$tmp/rejected/out" "$@"
    empty_parent
}
refuse 2 K0001 --item tone::exact
refuse 2 K0001 --item tone::exact --as tone::preview --max-error 1 --optimize unknown
refuse 2 K0001 --item tone::exact --as tone::preview --max-error 1 --unexpected
bad_table() {
    printf '%s' "$1" > invalid.json
    refuse 1 K0603 --item "$teacher" --as "$target" --keys "$tmp/invalid.json"
    message=$(sed -n "${2}p" "$here/../lookup_command/recorded/refused.txt")
    [ -n "$message" ] && grep -Fq -- "$message" events || failed "$1"
    printf '%s' "$1" | cmp - invalid.json
}
bad_table '[' 6
bad_table '[]' 1
bad_table '[7, 4]' 2
bad_table '[4, 4]' 4
bad_table '[0, -1]' 7
bad_table '[0, 4294967296]' 8
refuse 1 O0915 --item "$teacher" --as "$target" --keys "$tmp/example.json" --selection static \
    --expect-review sha256:1111111111111111111111111111111111111111111111111111111111111111
mkdir sentinel
printf 'keep me' > sentinel/learn.json
cp -R sentinel existing
reject 1 K0603 "$tmp/existing" --item "$teacher" --as "$target" --keys "$tmp/example.json" --selection static
diff -r sentinel existing
diff -r input original

published() { # CASE SELECTION
    [ "$rc" = 0 ] || failed "$1" "$2"
    [ -d "$output" ] && [ ! -L "$output" ] || fail "expected a new package at $output"
    (cd "$output" && find . -print | sort) | diff -u expected-files -
    [ -z "$(find "$output" ! -type d ! -type f -print)" ] || fail "unexpected file type in $output"
    "$tmp/check" "$1" events "$output" "$2" || failed "$1" "$2"
    for file in Kamotsu.toml src/search.spec.mkt src/tone.spec.mkt; do cmp "input/$file" "$output/$file"; done
    if [ "$1" = tone ]; then cmp "$input/src/search.mkt" "$output/src/search.mkt"
    else cmp "$input/src/tone.mkt" "$output/src/tone.mkt"; fi
    diff -r input original
}
checked() { # PACKAGE OBLIGATIONS
    "$verify" --package "$1" check > replay 2>&1 || { cat replay >&2; exit 1; }
    grep -Fq "proof replay accepted all $2 obligations" replay || { cat replay >&2; exit 1; }
}
tested() {
    "$verify" --package "$1" test > tests 2>&1 || { cat tests >&2; exit 1; }
    grep -Fq '20 of 20 tests and examples passed' tests || { cat tests >&2; exit 1; }
}
# Reference hashes from the same three tables as lookup_command/recorded/lookup.txt
# at 48cecfbf. A static report has no measurements or paths.
fit() { # CASE SELECTION SEARCH_HASH REPORT_HASH
    name=$1; mode=$2; source_hash=$3; report_hash=$4; shift 4
    if [ "$mode" = static ]; then set -- --selection static; fi
    if [ "$name" = example ]; then set -- "$@" --expect-review "$pin"; fi
    learn "$tmp/original" "$tmp/$name-$mode" --item "$teacher" --as "$target" --keys "$tmp/$name.json" "$@"
    published "$name" "$mode"
    digest "$output/src/search.mkt" "$source_hash"
    if [ "$mode" = static ]; then digest "$output/learn.json" "$report_hash"; fi
    checked "$output" 96
}
tables() {
    fit duplicate "$1" 266dad17005a5cb46cfd4407fe5ebf7131c477780e6bb7f21538398c08d131d7 27502f66c4b7edef61ed627f6d01c819662d6632da9822835882f62e418aa410
    fit stride "$1" 551ff1f0491b1074cb1ff2cb8c2d2841e248b681edea080feeed20807d3869aa 0f197fa6623e20f9de015c08adc6814d089617eb04be7c023d8dae1b8ce37e24
    grep -Fq 'target / 13' "$output/src/search.mkt"
    cp -R "$output" "unseen-$1"
    cat >> "unseen-$1/src/search.spec.mkt" <<'END'

example lookup([2, 2, 2], 2) admits Some(1);
example lookup([26, 26, 26], 26) admits Some(1);
example lookup([0, 19, 24], 24) admits Some(2);
example lookup([2, 2, 2], 2) admits Some(0);
END
    "$verify" --package "$tmp/unseen-$1" --message-format json test > events
    "$tmp/check" unseen events
}
tables static
fit example static 9a9ac871d1edd1a1f3fdd43b4eb633e473fa5352f09c3c5c49aa047fe6de83d9 e3d89389cd6dbc6e47955f9362535928a25a0c3cf291de70d80024b4c2a1dc22
tested "$output"

# Reproduce the single-module command test, then add a new declaration
# with the same fitted body. Reload each package without its report.
mkdir -p single/src
cp input/src/search*.mkt single/src/
cat > single/Kamotsu.toml <<'END'
[package]
name = "learned"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[library]
modules = ["search"]
END
cp -R single before
printf '%s' '[0,10,20,20,40,50]' > probe.json
probe() { # NAME REPORT_HASH SOURCE_HASH OBLIGATIONS TREE
    learn "$tmp/single" "$tmp/single-$1" --item "$teacher" --as "search::$1" --keys "$tmp/probe.json" --selection static
    [ "$rc" = 0 ] || failed "$1"
    cmp single/Kamotsu.toml "$output/Kamotsu.toml"
    digest "$output/learn.json" "$2"
    digest "$output/src/search.mkt" "$3"
    if [ "$1" = lookup ]; then
        cmp single/src/search.spec.mkt "$output/src/search.spec.mkt"
    else
        digest "$output/src/search.spec.mkt" 7acbf078a800bac120dccd6488d7f7fe4a5e7cc99eee594097c216d473836422
    fi
    grep -Fq '"output_sources": "sha256:'"$5"'"' "$output/learn.json"
    mv "$output/learn.json" "$tmp/$1.report"
    "$verify" --package "$output" --message-format json check > replay
    grep -Fq "proof replay accepted all $4 obligations" replay
    grep -F '"kind":"check"' replay | grep -Fq '"sources":"sha256:'"$5"'"'
    diff -r single before
}
# The pinned reports include four observations, four direct hits, six
# training rows and six probe queries, with zero assumptions.
probe lookup 67c5d1cb04e1d05c4b3633acd1e23e66d0e074812f7db3caaf8b36f01e0cb638 \
    04c2f305bda418aadf7e7a93201f57c6dc4f3767fe82d29f052a222e4b215c91 70 \
    8a702fc0ef77c7099ccb41cf480d4095f1224f4ea749d15ad56fe1dd7f488724
probe ranked d4d39a959cdbe86937ad83f93f419c35c196b05a955993a5ffc08e9b8eaba66a \
    31adb206f65738ddb824cd6a442e2eb99220b0e51aa27d79e2948b13913e3339 89 \
    2adef7412567fdf18fb8919237414900bf7ba9e1c8fa76c3aad5d8b015dca072
learn "$tmp/single" "$tmp/rejected/repinned" --item "$teacher" --as search::ranked \
    --keys "$tmp/probe.json" --selection static --expect-review sha256:ee1a3dcedbdccdfd4414423bfeac3c993281612966044e5c8a3e99a4df3a6c55
[ "$rc" = 1 ] && "$tmp/check" refused events O0915 || failed 'changed declaration with original pin'
printf '%s' '[0,2,1]' > probe.json
learn "$tmp/single" "$tmp/rejected/unsorted" --item "$teacher" --as "$target" --keys "$tmp/probe.json" --selection static
[ "$rc" = 1 ] && "$tmp/check" refused events K0603 || failed 'unsorted keys'
empty_parent
diff -r single before

if [ "$suite" != static ]; then
    tables native
    # A compiler failure after proof and validation must stop selection.
    # Keep the failure local to this invocation and check that it ran.
    mkdir broken capture
    cp "$here/../benchmark_command/tests/clang" broken/clang
    chmod +x broken/clang
    (
        export LEARN_CAPTURE="$tmp/capture" LEARN_CLANG_FAIL=1 PATH="$tmp/broken:$PATH"
        refuse 3 K0603 --item "$teacher" --as "$target" --keys "$tmp/example.json" --selection native
        grep -Fq 'native selection failed' events || failed 'native compiler failure'
        grep -Fq 'made to fail' events || failed 'native compiler failure message'
        [ -s capture/0/args ] && [ ! -e capture/1 ] || fail 'expected one compiler invocation'
    )
fi
if [ "$suite" = all ]; then
    reject 1 K0603 "$tmp/existing" --item tone::exact --as tone::preview --max-error 1
    diff -r sentinel existing
    learn "$tmp/original" "$tmp/tone" --item tone::exact --as tone::preview --max-error 1 --optimize latency
    published tone native
    checked "$output" 89
    cp -R tone first
    learn "$tmp/tone" "$tmp/both" --item "$teacher" --as "$target" --keys "$tmp/example.json" --expect-review "$pin" --optimize latency
    published both native
    diff -r first tone
    grep -Fq 'x / 256' both/src/tone.mkt
    grep -Fq 'target / 1000' both/src/search.mkt
    cmp example-static/src/search.mkt both/src/search.mkt
    rm both/learn.json
    checked "$tmp/both" 98
    tested "$tmp/both"
fi
for file in keys/*; do cmp "$file" "${file#keys/}"; done
diff -r input original
echo "Learn lookup command checks passed ($suite)"
