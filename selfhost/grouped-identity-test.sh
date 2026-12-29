#!/bin/sh
# Commit to the exact issued evidence and compare against an external ID.
set -eu
bin=$(CDPATH='' cd "$1" && pwd -P)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-release-id.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
fixture=$here/maintainer/complete-replay
release=$here/source-release.sh
pkg=$work/package
cp -R "$fixture/package" "$pkg"
pin=$fixture/source.stream
lock=$work/source.lock
check=$work/verify-only
mkdir "$check"
for name in makoto-derive makoto-package makoto-release-id; do
    ln -s "$bin/$name" "$check/$name"
done
"$bin/makoto-package" lock "$pkg" > "$lock"

# Verify the helper's own source before asking it to identify a release.
# This first build uses the original grouped path without --identity.
sh "$here/tools.sh" "$bin/makoto-seed" "$work" "$here" --prepare-release-id
helper=$work/tool-build/release_id
helper_pin=$here/source-pinned/release-id.stream
helper_lock=$here/source-pinned/release-id.sources
"$bin/makoto-package" lock "$helper" | cmp - "$helper_lock"
BIN=$bin sh "$release" build "$helper" "$helper_pin" "$work/rebuilt" \
    --groups "$helper_lock" --trace-first --link-name makoto-release-id
cmp "$work/rebuilt/program" "$bin/makoto-release-id"

# This reference is deliberately independent of the Makoto helper.
sum() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum | cut -c1-64
    else
        shasum -a 256 | cut -c1-64
    fi
}
reference() {
    mode=$1
    root=$2
    "$bin/makoto-package" "$mode-locked" "$pkg" "$lock" > "$work/code"
    {
        printf 'makoto-grouped-release/1\nmode %s\n' "$mode"
        printf 'name sha256:%s\n' "$(printf '%s' "$name" | sum)"
        printf 'source sha256:%s\n' "$(sum < "$lock")"
        printf 'inventory sha256:%s\n' "$(sum < "$pin")"
        printf 'proof sha256:%s\n' "$(sum < "$root/source.proof")"
        printf 'translation sha256:%s\n' "$(sum < "$work/code")"
        printf 'program sha256:%s\n' "$(sum < "$root/program")"
    } > "$work/record"
    printf 'sha256:%s\n' "$(sum < "$work/record")"
}
refuse() {
    status=0
    "$@" > "$work/out" 2> "$work/err" || status=$?
    [ "$status" = 1 ] && [ ! -s "$work/out" ] || exit 1
}
name='linked program'
plain="$work/plain bundle"
first=$(BIN=$bin sh "$release" build "$pkg" "$pin" "$plain" --groups "$lock" --identity --link-name "$name")
[ "$first" = "$(reference build "$plain")" ]
second=$(BIN=$check sh "$release" verify "$pkg" "$pin" "$plain" --groups "$lock" --identity "$first" --link-name "$name")
[ "$first" = "$second" ]
set -- "$lock" "$pin" "$plain/source.proof" "$work/code" "$plain/program"
tool=$check/makoto-release-id
refuse "$tool" build-checked "$name" "$@" "$first"
refuse "$tool" build other "$@" "$first"
refuse "$tool" build "$name" "$@" "$first" extra
refuse "$tool" build "$name" "$@" ""
refuse "$tool" unknown "$name" "$@"
printf 'x' > "$work/long"
cat "$lock" >> "$work/long"
refuse "$tool" build "$name" "$work/long" "$pin" "$plain/source.proof" "$work/code" "$plain/program"
: > "$work/empty"
refuse "$tool" build "$name" "$lock" "$pin" "$work/empty" "$work/code" "$plain/program"

# Missing, malformed and misplaced expected IDs cannot disable a check.
for arg in '' bad --checked; do
    rc=0
    BIN=$check sh "$release" verify "$pkg" "$pin" "$plain" --groups "$lock" \
        --identity "$arg" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
rc=0
BIN=$check sh "$release" verify "$pkg" "$pin" "$plain" --groups "$lock" --identity > "$work/out" 2> "$work/err" || rc=$?
[ "$rc" = 2 ] && [ ! -s "$work/out" ] || exit 1

# Different valid proofs replay under the same lock and inventory. They
# produce the same program while naming different grouped releases.
trace=$work/trace
BIN=$bin sh "$release" build "$pkg" "$pin" "$trace" --groups "$lock" --trace-first --link-name "$name"
cmp "$plain/program" "$trace/program"
if cmp -s "$plain/source.proof" "$trace/source.proof"; then exit 1; fi
other=$(reference build "$trace")
[ "$first" != "$other" ]
refuse env BIN="$check" sh "$release" verify "$pkg" "$pin" "$trace" --groups "$lock" --identity "$first" --link-name "$name"
grep -Fq 'Grouped release identity check failed.' "$work/err"
again=$(BIN=$check sh "$release" verify "$pkg" "$pin" "$trace" --groups "$lock" --identity "$other" --link-name "$name")
[ "$other" = "$again" ]

# A caller-selected ID cannot make malformed receipts valid. The
# verifier still rejects them with their own matching identity.
printf '0\n' >> "$trace/source.proof"
damaged=$(reference build "$trace")
refuse env BIN="$check" sh "$release" verify "$pkg" "$pin" "$trace" --groups "$lock" --identity "$damaged" --link-name "$name"
if grep -Fq 'Grouped release identity check failed.' "$work/err"; then exit 1; fi

checked=$work/checked
id=$(BIN=$bin sh "$release" build "$pkg" "$pin" "$checked" --groups "$lock" --identity --checked --link-name "$name")
[ "$id" = "$(reference build-checked "$checked")" ]
[ "$id" != "$first" ]
[ "$id" = "$(BIN=$check sh "$release" verify "$pkg" "$pin" "$checked" --groups "$lock" --identity "$id" --checked --link-name "$name")" ]

# A missing helper cannot publish a partial release.
ln -s "$bin/makoto-reissue" "$check/makoto-reissue"
rm "$check/makoto-release-id"
refuse env BIN="$check" sh "$release" build "$pkg" "$pin" "$work/refused" --groups "$lock" --identity
[ ! -e "$work/refused" ]
for entry in "$work"/refused.build.*; do [ ! -e "$entry" ]; done
echo 'Reproduced the identity helper and matched independent IDs for two modes and two valid proof streams.'
