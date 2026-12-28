#!/bin/sh
# Exercise the Makoto driver on small records without building Rust observers.
set -eu
source_dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -R "$source_dir/Kamotsu.toml" "$source_dir/src" "$work/"
"${KAMOTSU:-kamotsu}" --package "$work" build
cd "$work"
checker=target/debug/compiler_checks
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
echo "Compiler comparison controls passed"
