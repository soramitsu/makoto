#!/bin/sh
# Diagnostic only. Compare every byte of the specification definitions
# generated from the unmodified library closure and test source binding.
set -eu
generate=$1
package=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
root=$here/norito-pinned/norito
if [ "$#" = 3 ]; then root=$3; fi
lock="$here/norito.sources"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

check_digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        digest=$(sha256sum < "$1")
    else
        digest=$(shasum -a 256 < "$1")
    fi
    digest=${digest%% *}
    [ "$digest" = "$2" ] || { echo "Unexpected digest $digest for $1" >&2; exit 1; }
}
reject() {
    code=0
    "$generate" "$1" "$2" >"$tmp/out" || code=$?
    [ "$code" = 1 ] && [ ! -s "$tmp/out" ] || { echo "Expected refusal for $3" >&2; exit 1; }
}

"$package" locked "$root" "$lock" >"$tmp/input"
check_digest "$tmp/input" 80bdae84e4bbadbc0028e69ecb24e642d966746ddf12eb59e76017678dba419e
"$generate" "$root" "$lock" >"$tmp/defs"
check_digest "$tmp/defs" 6e9d53c01d6d85d41fc01834bb5a5c752784ba2ef9ee2ba154c4f70ca084dce2
"$generate" "$root" "$lock" models >"$tmp/prefix"
check_digest "$tmp/prefix" c8c321084eb264ec40d79d0c3868d8244ae0f2c7696c56cda8d879da51ed3854
"$generate" "$root" "$lock" lemmas >"$tmp/lemmas"
check_digest "$tmp/lemmas" cda5224413d9639140fcb652cc6c2436eb1afa66c87b5f31fcd1046ca43bd6e3
"$generate" "$root" "$lock" declarations >"$tmp/decl"
check_digest "$tmp/decl" f55848ad70e6fa85ceecc2b027452570ece7371c59e5793e9aeb25944ce846e0
"$generate" "$root" "$lock" contracts >"$tmp/contracts"
check_digest "$tmp/contracts" 7546dca221d82fdb1b0630744954b81c2151369baf515c419dbc3272e66112dd
"$generate" "$root" "$lock" archive >"$tmp/archive"
check_digest "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c
test "$(wc -c <"$tmp/archive")" -eq 12064999
test "$(tr -cd '\000' <"$tmp/archive" | wc -c)" -eq 5609
for dep in norito simdutf8 sha2; do
    mkdir "$tmp/$dep"
    cp "$root/../$dep/Kamotsu.toml" "$tmp/$dep/"
    cp -R "$root/../$dep/src" "$tmp/$dep/"
done
testroot="$tmp/norito"
head -c85 "$lock" >"$tmp/truncated"
reject "$testroot" "$tmp/truncated" "truncated source lock"
printf '\n' >> "$tmp/sha2/src/sha2.mkt"
reject "$testroot" "$lock" "implementation changed in a dependency"
cp "$root/../sha2/src/sha2.mkt" "$tmp/sha2/src/"
sed 's/"encoder", "frame"/"frame", "encoder"/' "$root/Kamotsu.toml" >"$testroot/Kamotsu.toml"
reject "$testroot" "$lock" "changed module order"
cp "$root/Kamotsu.toml" "$testroot/"
sed 's/data\[0\] == 78/data[0] == 79/' "$root/src/frame.spec.mkt" >"$testroot/src/frame.spec.mkt"
reject "$testroot" "$lock" "changed specification"
"$package" freeze "$testroot" "$tmp/changed"
"$generate" "$testroot" "$tmp/changed" >"$tmp/alternate"
sed '/^def m_frame.sf_magic /{n;s/(78 : Int)/(79 : Int)/;}' "$tmp/defs" >"$tmp/expected"
cmp "$tmp/alternate" "$tmp/expected"
if cmp -s "$tmp/alternate" "$tmp/defs"; then exit 1; fi
sed 's/data\[0\] == 78/missing_guard(data)/' "$root/src/frame.spec.mkt" >"$testroot/src/frame.spec.mkt"
"$package" freeze "$testroot" "$tmp/unknown"
reject "$testroot" "$tmp/unknown" "unknown call with new source lock"
sed 's/data\[0\] == 78/data[1] == 78/' "$root/src/frame.spec.mkt" >"$testroot/src/frame.spec.mkt"
"$package" freeze "$testroot" "$tmp/offset"
"$generate" "$testroot" "$tmp/offset" models >"$tmp/alt-prefix"
if cmp -s "$tmp/prefix" "$tmp/alt-prefix"; then exit 1; fi
tr '\000' '\n' <"$tmp/alt-prefix" | sed -n '/^frame::magic#d.spec_wf.1$/,/^frame::magic#d.spec_wf.2$/p' >"$tmp/bounds"
grep -Fq '((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) < (Makoto.Seq.len x0_data))' "$tmp/bounds"
cp "$root/src/frame.spec.mkt" "$testroot/src/"
sed 's/digits_le(data, at + 1, n - 1, value/digits_le(data, at + 1, n, value/' "$root/src/payload.proof.mkt" >"$testroot/src/payload.proof.mkt"
reject "$testroot" "$lock" "changed measure in a proof file"
"$package" freeze "$testroot" "$tmp/recursive"
"$generate" "$testroot" "$tmp/recursive" lemmas >"$tmp/recur"
tr '\000' '\n' <"$tmp/recur" | sed -n '/^payload::digits_le#s5.termination.1$/,/^payload::digits_le#d.lemma.1$/p' >"$tmp/termination"
grep -Fq '((0 : Int) ≤ x0_n) ∧ (x0_n < x0_n)' "$tmp/termination"
sed 's/digits_le(data, at + 1, n - 1, value/unbound_call(data, at + 1, n - 1, value/' "$root/src/payload.proof.mkt" >"$testroot/src/payload.proof.mkt"
"$package" freeze "$testroot" "$tmp/unsupported"
code=0
"$generate" "$testroot" "$tmp/unsupported" lemmas >"$tmp/failed" || code=$?
[ "$code" = 1 ] && [ ! -s "$tmp/failed" ] || exit 1
cp "$root/src/payload.proof.mkt" "$testroot/src/"
sed 's/example payload_start(Layout::Fixed, 16) == 48;/example payload_start(Layout::Fixed, 16) != 48;/' "$root/src/frame.spec.mkt" >"$testroot/src/frame.spec.mkt"
reject "$testroot" "$lock" "changed example"
"$package" freeze "$testroot" "$tmp/negative"
"$generate" "$testroot" "$tmp/negative" declarations >"$tmp/reversed"
tr '\000' '\n' <"$tmp/reversed" | grep -A1 '^frame::@example1#d.example.2$' >"$tmp/check"
grep -Fq '¬((((48 : Int) = (0 : Int)) ∨ ((48 : Int) ≥ (40 : Int)))' "$tmp/check"
sed 's/example payload_start(Layout::Fixed, 16) == 48;/example missing(Layout::Fixed, 16) == 48;/' "$root/src/frame.spec.mkt" >"$testroot/src/frame.spec.mkt"
"$package" freeze "$testroot" "$tmp/no-callee"
code=0
"$generate" "$testroot" "$tmp/no-callee" declarations >"$tmp/failed" || code=$?
[ "$code" = 1 ] && [ ! -s "$tmp/failed" ] || exit 1
cp "$root/src/frame.spec.mkt" "$testroot/src/"
sed 's/pub fn payload_start(layout: Layout, alignment: usize)/pub fn payload_start(layout: Layout, alignment: u32)/' "$root/src/frame.mkt" >"$testroot/src/frame.mkt"
"$package" freeze "$testroot" "$tmp/changed-signature"
code=0
"$generate" "$testroot" "$tmp/changed-signature" contracts >"$tmp/failed" || code=$?
[ "$code" = 1 ] && [ ! -s "$tmp/failed" ] || exit 1
sed 's/const HEADER_SIZE: usize = 40;/const HEADER_SIZE: usize = 41;/' "$root/src/frame.mkt" >"$testroot/src/frame.mkt"
"$package" freeze "$testroot" "$tmp/changed-private"
"$generate" "$testroot" "$tmp/changed-private" contracts >"$tmp/changed-contracts"
tr '\000' '\n' <"$tmp/changed-contracts" | sed -n '/^frame::write_header#d.spec_wf.1$/,/^frame::write_header#d.spec_wf.2$/p' >"$tmp/adjusted"
grep -Fq '(41 : Int) ≤ x0_start' "$tmp/adjusted"
cp "$root/src/frame.mkt" "$testroot/src/"
# An implementation-only change must affect the matching obligation.
# This subtraction is unsafe for index == 3 under the existing contract.
sed 's/((3 - index) as u32)/((2 - index) as u32)/' "$root/src/literal.mkt" >"$testroot/src/literal.mkt"
code=0
"$generate" "$testroot" "$lock" archive >"$tmp/failed" || code=$?
[ "$code" = 1 ] && [ ! -s "$tmp/failed" ] || exit 1
"$package" freeze "$testroot" "$tmp/body"
"$generate" "$testroot" "$tmp/body" archive >"$tmp/mutant"
if cmp -s "$tmp/mutant" "$tmp/archive"; then exit 1; fi
tr '\000' '\n' <"$tmp/mutant" | sed -n '/^literal::digit#s0.overflow.1$/,/^literal::digit#s1.overflow.1$/p' >"$tmp/overflow"
grep -Fq '((0 : Int) ≤ ((2 : Int) - x0_index))' "$tmp/overflow"
cp "$root/src/literal.mkt" "$testroot/src/"
refuse_archive() {
    "$package" freeze "$testroot" "$tmp/$1"
    code=0
    "$generate" "$testroot" "$tmp/$1" archive >"$tmp/failed" || code=$?
    [ "$code" = 1 ] && [ ! -s "$tmp/failed" ] || { echo "Expected archive refusal for $1" >&2; exit 1; }
}
sed 's/prefix_crc(&prefix, prefix.len())/no_such_function(\&prefix, prefix.len())/' "$root/src/literal.mkt" >"$testroot/src/literal.mkt"
refuse_archive unresolved-call
cp "$root/src/literal.mkt" "$testroot/src/"
sed 's/append_digit(before, out/unknown_lemma(before, out/' "$root/src/payload.mkt" >"$testroot/src/payload.mkt"
refuse_archive unresolved-lemma
sed 's/width == 1 || width == 2/width == 1 || missing == 2/' "$root/src/payload.mkt" >"$testroot/src/payload.mkt"
refuse_archive missing-local
sed '/^        Layout::Compact => 2,$/d' "$root/src/payload.mkt" >"$testroot/src/payload.mkt"
refuse_archive missing-pattern
echo "Compared 2,804 Norito formulas and definitions with 21 source controls"
