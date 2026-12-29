#!/bin/sh
# Exercise the Makoto driver on small records without building Rust observers.
set -eu
source_dir=$(CDPATH="" cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
checker=$(sh "$source_dir/build.sh" "$work")
checker=$(realpath "$checker")
cd "$work"
# Both predicate spellings produce the same suffix. Replacing the first
# frees its earlier text for the unqualified program name.
cat > files.json <<'JSON'
{"rust":[["example","r##\"fn main() { if PRED { } }\"##"]],
 "templates":[["PRED",["< 128",">= 128"]]],
 "samples":[["a","initial"],["a","replacement"],["b","initial"],["c","initial"]],
 "libraries":{
  "frame.spec":"const CRC_NIBBLE\n// The frame model",
  "frame":"fn crc64_xz\nfn write_word(",
  "literal.spec":"spec fn bits\nspec fn hex_digit",
  "literal":"pub fn checksum(",
  "simdutf8":"const UTF8_HIGH:\npub fn valid_utf8(\n#[test]",
  "simdutf8.spec":"/// The validator's exact decision",
  "scalar-text":"plain","block":"first","word_pair":"second","prefix":"last"
 }}
JSON
"$checker" files.json > actual
grep -Fq '["example-01-_128","fn main() { if >= 128 { } }"],["example-01","fn main() { if < 128 { } }"]' actual
grep -Fq '["a","replacement"],["b","initial"]]' actual
sed 's/CRC_NIBBLE/UNRELATED/' files.json > absent.json
if "$checker" absent.json > actual 2> error; then exit 1; fi
test ! -s actual

printf 'makoto_namespace_Widget::Cell::next makoto_namespace_Widget::Cell::next\n' > left.c
printf 'makoto_namespace_6Widget4Cell_next makoto_namespace_6Widget4Cell_next\n' > right.c
cat > reports.json <<'JSON'
{"programs":3,"controls":false,"emitted":[
 ["text",{"checked":"left.c"},{"checked":"right.c"}],
 ["lapsed",{"refused":"E0890 (E0916)"},{"refused":"E0668"}],
 ["stricter",{},{"refused":"E0668"}]
]}
JSON
cat > calls.json <<'JSON'
{"calls":[{"program":"f","functions":2,"with_heap_values":1,"returned":6,
 "faults":1,"without_result":0,"not_run":[],"rewrites":{"group":7},"different":[]}],
 "controls":[["control",{"planted":1,"different":["changed"]}]]}
JSON
"$checker" reports.json > actual
grep -Fq '"renamed":{"text checked":1},"different":{},"stricter":["stricter"],"ok":true' actual
"$checker" calls.json > actual
grep -Fq '"programs_with_rewrite":{"group":1}' actual
grep -Fq '"found":true,"first":["changed"]}},"ok":true' actual

sed 's/E0890 (E0916)/E0890 (E0916) U0002/' reports.json > wrong.json
"$checker" wrong.json > actual
grep -Fq '"lapsed":["E0890 (E0916) U0002","E0668"]' actual
grep -Fq '"ok":false' actual
sed 's/"changed"//' calls.json > missing.json
"$checker" missing.json > actual
grep -Fq '"found":false,"first":[]}},"ok":false' actual
printf 'makoto_namespace_6Widget5Cell_next makoto_namespace_6Widget4Cell_next\n' > right.c
"$checker" reports.json > actual
grep -Fq '"text checked":["the texts differ"]' actual
grep -Fq '"ok":false' actual
printf '{"calls":[{}]}\n' > malformed.json
if "$checker" malformed.json > actual 2> error; then exit 1; fi
test ! -s actual
grep -Fq 'invalid compiler comparison inputs' error

# Check both processes' JSON-lines protocol, including duplicate or
# incomplete reports. Failure must not leave a publishable report.
check() {
    expected=$1
    shift
    code=0
    "$checker" "$@" >observed 2>error || code=$?
    test "$code" = "$expected"
    if test "$code" = 2; then test ! -s observed; fi
}
check 0 controls list
test "$(wc -l <observed)" -eq 21
grep -Fxq carried-copy observed
check 0 plant fault-place
printf 'slice_sum-01\000\\163\\065\\056\\142\000\\163\\066\\056\\142\000' >expected.bin
cmp expected.bin observed
check 2 plant missing
check 0 manifest '/work tree' driver
grep -Fxq 'name = "native_claims"' observed
grep -Fxq 'makoto-base = { path = "/work tree/crates/makoto-base" }' observed
grep -Fxq 'overflow-checks = true' observed
check 2 manifest /work unknown

printf '%s\n' '{"program":"z","refused":"E0668"}' '{"program":"a","refused":"E0668"}' >before
printf '%s\n' '{"program":"a","refused":"E0668"}' '{"program":"z","refused":"E0668"}' >after
check 0 emissions before after 2 0
grep -Fq '"emitted":[["a",{"refused":"E0668"},{"refused":"E0668"}],["z",' observed
check 2 emissions before after 3 0
sed 's/"z"/"a"/' before >duplicate
check 2 emissions duplicate after 2 0
check 2 emissions after duplicate 2 0
sed 's/"z"/"b"/' before >wrong
check 2 emissions wrong after 2 0

printf '%s\n' '{"program":"a","functions":1,"with_heap_values":0,"returned":2,"faults":0,"without_result":0,"not_run":[],"rewrites":{},"different":[]}' >lines
printf '%s\n' '{"program":"a","planted":1,"different":["mismatch"]}' >change
check 0 observed lines
check 1 observed change sum-group
mv observed planted
check 0 calls lines planted 1
"$checker" observed >checked
printf '%s\n' left.c right.c >sources
: >empty
check 0 report calls checked sources empty 4 result 60 0 1
grep -Fq '1 programs with 1 functions' observed
grep -Fq '"schema": "makoto.native.v0"' result
grep -Fq '"left.c": "' result
check 2 report calls checked sources empty 4 result 60 0 1
printf 'absent.c\n' >missing
check 2 report calls checked missing empty 4 refused 60 0 1
test ! -e refused
check 2 observed empty
check 2 observed malformed.json
check 2 calls lines planted 0
check 0 calls lines empty 0
"$checker" observed >checked
check 0 report calls checked sources empty 0 plain 1 0 1
if grep -q '"controls"' plain; then exit 1; fi
"$checker" missing.json >checked
check 1 report calls checked sources empty 1 missed 1 0 1
grep -Fq 'NOT found, planted in 1 files' observed
grep -Fq '"found": false' missed
echo "Compiler comparison controls passed"
