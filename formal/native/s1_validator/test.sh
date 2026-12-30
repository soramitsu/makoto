#!/bin/sh
# Fixed graph and type rows keep the transport test independent of Lean.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $# in
    0) cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
       "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
       bin=$tmp/target/debug/s1_validator ;;
    1) case "$1" in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
cd "$tmp"
refuse() {
    status=0
    "$bin" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "expected ordinary refusal for $*" >&2
        exit 1
    fi
}
mkdir core
while read -r package count; do
    echo "$package"
    jq -cn --arg name "$package" --argjson count "$count" \
        '{package:$name,fns:[range($count)|{}]}' >"core/$package.json"
done <"$here/fixture/packages" >names
gzip -dc "$here/fixture/declarations.gz" >declarations
cp "$here/fixture/edges" edges
"$bin" rows core names edges declarations >./rows
i=0
while [ "$i" -lt 14 ]; do
    "$bin" control rows "$i" >"control$i"
    i=$((i+1))
done
shasum -a 256 -c "$here/fixture/reference.sha256"
refuse control rows 14
refuse control rows 0 extra
sed 's/^function mask 5 7 /function mask 5 /' rows >bad
refuse control bad 0
grep -q 'unexpected original edge' error
sed 's/^function mask 7$/function mask 7 5/' rows >bad
refuse control bad 1
sed '/^function mask 5 /d' rows >bad
refuse control bad 0
sed '1d' edges >bad
refuse rows core names bad declarations
sed '2s/5 4/5 7/' edges >bad
refuse rows core names bad declarations
grep -q 'repeated or unordered' error
sed '1s/5 7/5 2/' edges >bad
refuse rows core names bad declarations
sed '1s/5 7/20 7/' edges >bad
refuse rows core names bad declarations
sed '1s/5 7/5 20/' edges >bad
refuse rows core names bad declarations
sed '1s/lemma/other/' declarations >bad
refuse rows core names edges bad
sed '2s/spec/lemma/' declarations >bad
refuse rows core names edges bad
sed '1d' declarations >bad
refuse rows core names edges bad
sed '1s/$/ 2 2/' declarations >bad
refuse rows core names edges bad
sed '1s/$/ 1 2/' declarations >bad
refuse rows core names edges bad
sed '1s/mask/codec/' core/mask.json >bad
mv bad core/mask.json
refuse rows core names edges declarations
grep -q 'mismatched package name' error
# Changes to non-Rust source data and optional build scripts count too.
mkdir sources
touch sources/Cargo.lock sources/Cargo.toml
for name in makoto-base makoto-core makoto-validate; do
    dir=sources/crates/$name
    mkdir -p "$dir/src/nested"
    touch "$dir/Cargo.toml" "$dir/src/lib.rs" "$dir/src/nested/table"
done
"$bin" sources sources >baseline
dir=sources/crates/makoto-validate
echo changed >"$dir/src/nested/table"
"$bin" sources sources >observed
if cmp -s baseline observed; then exit 1; fi
: >"$dir/src/nested/table"
touch "$dir/build.rs"
"$bin" sources sources >observed
if cmp -s baseline observed; then exit 1; fi
rm sources/Cargo.lock
refuse sources sources
echo 'Matched 1,036 declaration rows and 14 ordered edits. Checked malformed graphs and source changes.'

# Original Lean probe output and the independent driver's byte digests.
gzip -dc "$here/fixture/rows.jsonl.gz" >joins
gzip -dc "$here/fixture/branches.jsonl.gz" >branches
gzip -dc "$here/fixture/nested.jsonl.gz" >nested
gzip -dc "$here/fixture/windows.jsonl.gz" >windows
cp "$here/fixture/nested.txt" selection
cp "$here/fixture/host.txt" host-selection
for key in roots layers targets; do "$bin" join-plan "$key" >"$key"; done
for n in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19; do
    case "$n" in 7|8|9|10|12) inputs=branches ;; 13|14) inputs=nested ;; 15|16|17|18|19) inputs=windows ;; *) inputs=joins ;; esac
    "$bin" join-rows "$inputs" "$n" >"join$n"
done
shasum -a 256 -c "$here/fixture/joins.sha256"
refuse join-plan other
refuse join-rows joins 13
refuse join-rows nested 15
refuse join-rows windows 20
refuse join-rows join19 15
refuse join-rows join16 16
refuse join-rows join17 17
refuse join-rows join18 18
refuse join-rows branches 14
sed '1d' nested >bad
refuse join-rows bad 13
refuse join-rows join14 14
refuse join-rows joins 12
refuse join-rows branches 11
sed '1d' branches >bad
refuse join-rows bad 7
sed '1s/.*/[{},null,null,null,false]/' branches >bad
refuse join-rows bad 7
sed '$s/.*/[[],[],[],[],[]]/' joins >bad
refuse join-rows bad 1
refuse join-rows bad 6
printf 'Checked 4225 Rust joins on 65 optional states.\n' >positive
refuse join-check positive 11 0
echo 'Checked 48 Rust If traces and function verdicts (21 accepted, 27 refused).' >>positive
refuse join-check positive 11 0
echo 'Checked 6 Rust nested verdicts (1 accepted, 5 refused).' >>positive
refuse join-check positive 11 0
echo 'Checked 71 Windows starts and 764 statement exits in 15 Rust programs.' >>positive
"$bin" join-check positive 11 0 >reported
cmp positive reported
refuse join-check positive 11 1
refuse join-check positive 0 1
i=0
for what in 0/0 64/64 64/64 64/64 64/64 64/64 64/64 'branch 0/yes' 'branch 0/no' 'branch 0/joined' 'branch 0/verdict' 'nested 0/verdict' \
    'windows identity' 'windows mask/5/0' 'windows mask/5/1' 'windows length'; do
    if [ "$i" = 11 ]; then i=14; fi
    if [ "$i" = 15 ]; then i=16; fi
    echo "assertion failed: join mismatch at $what" >log
    "$bin" join-check log "$i" 101 >reply
    test ! -s reply
    refuse join-check log "$i" 0
    echo "assertion failed: join mismatch at ${what}0" >log
    refuse join-check log "$i" 101
    i=$((i+1))
done
printf 'tests' >original
printf 'harness' >observer
digest() { shasum -a 256 | cut -d' ' -f1; }
manifest() { printf '{"crates/makoto-validate/src":{"validate/tests.rs":"%s"}}' "$1"; }
manifest "$(digest <original)" >before
manifest "$(printf 'tests\nharness' | digest)" >expected
"$bin" join-source before original observer >patched
cmp expected patched
echo x >>original
refuse join-source before original observer
echo 'Matched the four Lean tables, all sixteen changes and the instrumented Rust test digest.'

printf '%s\n' first 'Some(state) => cur = self.stmt(s, state),' last >block
printf '%s\n' first 'Some(state) => cur = tests::nested_statement(self, s, state),' last >hooked
"$bin" nested-hook block >altered
cmp hooked altered
cat block block >twice
refuse nested-hook twice
cat block hooked >twice
refuse nested-hook twice
refuse nested-hook hooked
refuse nested-hook observer
body_manifest() { printf '{"crates/makoto-validate/src":{"validate.rs":"%s"}}' "$1"; }
body_manifest "$(digest <block)" >before
body_manifest "$(digest <hooked)" >expected
"$bin" nested-source before block >patched
cmp expected patched
refuse nested-source patched block
echo x >>block
refuse nested-source before block
echo 'Checked the nested observer placement, single use and source digests.'
