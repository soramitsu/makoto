#!/bin/sh
# Check public evaluation with both package identities. The independent
# fixture calculation in reference-check.sh checks the digests themselves.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
MAKOTO_TOOLS=${1:-$root/target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-review-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C MAKOTO_TOOLS
if [ -z "${EVALUATE_PARTS:-}" ]; then
    EVALUATE_PARTS=$tmp/parts
    sh "$here/../evaluate/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$EVALUATE_PARTS"
fi
if [ -z "${LEARN_REVIEW_TOOL:-}" ]; then
    LEARN_REVIEW_TOOL=$tmp/review
    sh "$here/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_REVIEW_TOOL"
fi
export EVALUATE_PARTS LEARN_REVIEW_TOOL
learn=$here/../general/learn.sh
base=$tmp/'sample package'
cp -R "$here/../evaluate/cases/basic" "$base"

evaluate() {
    sh "$learn" "$base" --evaluate --item sample::line --input 100 "$@"
}
refuse() {
    status=0
    evaluate "$@" > "$tmp/stdout" 2> "$tmp/stderr" || status=$?
    test "$status" = "$want" && test ! -s "$tmp/stdout" && test -s "$tmp/stderr" || {
        echo "expected status $want with no report, got $status" >&2
        exit 1
    }
}
want=2
refuse --package-review
refuse --package-review --message-format human
refuse --package-review --message-format json --package-review
set -- --message-format json --package-review
evaluate "$@" --as calibration::corrected --model "$root/examples/learn-general" > "$tmp/pair"
jq -e '
    .schema == "makoto-evaluate/1" and .original.item == "sample::line" and
    .original.sources != .learned.sources and .original.review_digest != .learned.review_digest and
    ([.original,.learned] | all(.[]; [.source_lock_digest,.sources,.review_digest] |
        all(.[]; test("^sha256:[0-9a-f]{64}$")))) and
    .rows[0].signed_error == ["-1"]
' "$tmp/pair" >/dev/null
evaluate --package-review --as sample::line --message-format json > "$tmp/same"
jq -e --slurpfile pair "$tmp/pair" '
    .original == .learned and .original == $pair[0].original and .comparison.exact == 1
' "$tmp/same" >/dev/null

# An implementation edit changes both source identities. A subsequent
# script changes only the inventory. A policy also changes the subject.
echo '// edit' >> "$base/src/sample.mkt"
evaluate "$@" > "$tmp/body"
jq -e --slurpfile old "$tmp/same" '
    .original as $a | $old[0].original as $b |
    $a.sources != $b.sources and $a.source_lock_digest != $b.source_lock_digest and
    $a.review_digest == $b.review_digest
' "$tmp/body" >/dev/null
mkdir -p "$base/proofs/sample"
echo '-- line' > "$base/proofs/sample/line.proof"
evaluate "$@" > "$tmp/script"
jq -e --slurpfile old "$tmp/body" '
    .original as $a | $old[0].original as $b |
    $a.sources != $b.sources and $a.source_lock_digest == $b.source_lock_digest and
    $a.review_digest == $b.review_digest
' "$tmp/script" >/dev/null
printf '[specification]\npositive_examples = 2\n' > "$base/Kotowari.toml"
evaluate "$@" > "$tmp/policy"
jq -e --slurpfile old "$tmp/script" '
    .original as $a | $old[0].original as $b |
    $a.sources != $b.sources and $a.source_lock_digest == $b.source_lock_digest and
    $a.review_digest != $b.review_digest
' "$tmp/policy" >/dev/null
echo 'pub fn other() -> u8 { 0 }' >> "$base/src/sample.mkt"
evaluate "$@" > "$tmp/unsealed"
jq -e '.original | has("review_digest") and .review_digest == null and (.sources | type == "string")' "$tmp/unsealed" >/dev/null

# Reject unsupported metadata even for packages without a candidate.
want=1
echo 'unknown = 3' >> "$base/Kotowari.toml"
refuse "$@"
mv "$base/Kotowari.toml" "$tmp/elsewhere"
ln -s "$tmp/elsewhere" "$base/Kotowari.toml"
refuse "$@"
rm "$base/Kotowari.toml"
touch "$base/Kamotsu.sources.lock"
refuse "$@"
rm "$base/Kamotsu.sources.lock"
touch "$base/src/undeclared.spec.mkt"
refuse "$@"
rm "$base/src/undeclared.spec.mkt"
echo '-- orphan' > "$base/proofs/sample/absent.proof"
refuse "$@"
rm "$base/proofs/sample/absent.proof"
echo 'fn invalid() -> u8 { false }' >> "$base/src/sample.mkt"
refuse "$@"
test ! -e "$base/Kamotsu.lock"
echo 'Checked saved package identities, unchanged contracts, unavailable reviews and refused metadata.'
