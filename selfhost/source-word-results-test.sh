#!/bin/sh
# Compare explicit and repeated result literals with independent S0 pins.
# Equal Int encodings for u64 and usize still need distinct source locks.
set -eu
export LC_ALL=C
derive=${1:?path to makoto-derive}
driver=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixture=$here/maintainer/word-results
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-results.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/pkg
mkdir -p "$pkg/src"
cp "$fixture/Kamotsu.toml" "$pkg/"
cp "$fixture/main.mkt" "$pkg/src/"
reject() {
    status=0
    "$derive" "$@" > "$work/refused" 2> "$work/error" || status=$?
    case "$status" in 1|3) ;; *) echo "Unexpected verifier status $status for $1" >&2; exit 1 ;; esac
    test ! -s "$work/refused"
}
for word in u32 u64 usize; do
    pin=$fixture/$word.pin
    spec=$pkg/src/__rows.spec.mkt
    for file in __rows.mkt __rows.spec.mkt; do
        sed "s/u64/$word/g" "$fixture/$file" > "$pkg/src/$file"
    done
    "$derive" source-payload-candidate-v1 "$pkg" > "$work/candidate"
    cmp "$work/candidate" "$pin"
    "$derive" evidence-lock-v1 payload "$pin" > "$work/source.lock"
    "$driver" lock "$pkg" > "$work/direct"
    cmp "$work/source.lock" "$work/direct"
    wire=$work/$word.proofs
    "$derive" issue-payload-v1 "$pkg" "$pin" > "$wire"
    test "$(wc -l < "$wire" | tr -d ' ')" = 8
    "$derive" source-payload-v1 "$pkg" "$pin" "$wire"
    for action in build build-checked; do
        "$derive" source-payload-v1 "$pkg" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$pkg" "$work/source.lock" > "$work/direct.c"
        test -s "$work/direct.c"
        cmp "$work/verified.c" "$work/direct.c"
    done
    cp "$spec" "$work/good"
    for change in 's/== \[0, 0\]/== [0]/' 's/== \[0, 0\]/== [0,0,0]/' \
        's/; 2\];$/; 3];/' 's/; 2\];$/; 0];/' 's/== \[0, 0\]/== [0,1]/' \
        's/forbids .*/forbids [0,0];/' 's/::MAX/::MIN/' 's/::MAX/::MAX + 1/'; do
        sed "$change" "$work/good" > "$spec"
        if cmp -s "$spec" "$work/good"; then exit 1; fi
        reject source-payload-candidate-v1 "$pkg"
        reject source-payload-v1 "$pkg" "$pin" "$wire" --build
    done
    case $word in u32) wrong=u64 ;; u64) wrong=usize ;; usize) wrong=u64 ;; esac
    sed "s/$word::MAX/$wrong::MAX/" "$work/good" > "$spec"
    reject source-payload-candidate-v1 "$pkg"
    cp "$work/good" "$spec"
done
reject source-payload-v1 "$pkg" "$fixture/usize.pin" "$work/u64.proofs" --build-checked
echo 'Matched 24 statements, both locked translations and all width, value and evidence refusals.'
