#!/bin/sh
# Test that blake3.sh refuses wrong vectors before it builds anything.
#   blake3-test.sh
set -eu
[ "$#" = 0 ] || { echo "usage: blake3-test.sh" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-blake3-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
count=0
refused() {
    text=$1
    shift
    status=0
    sh "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" != 1 ] || [ -s "$tmp/out" ] || ! grep -qF "$text" "$tmp/err"; then
        cat "$tmp/err" >&2
        echo "blake3-test.sh: exit $status in place of: $text" >&2
        exit 1
    fi
    count=$((count + 1))
}
mkdir "$tmp/export" "$tmp/study"
# An export without the package shows that the vectors came first.
sed '$s/.$/x/' "$here/blake3_vectors.txt" > "$tmp/changed.txt"
refused 'other BLAKE3 outputs' "$here/blake3.sh" "$tmp/export" --vectors "$tmp/changed.txt"
: > "$tmp/empty.txt"
refused 'other BLAKE3 outputs' "$here/blake3.sh" "$tmp/export" --vectors "$tmp/empty.txt"
refused 'no blake3 in' "$here/blake3.sh" "$tmp/export" --vectors "$here/blake3_vectors.txt"
refused 'no blake3 in' "$here/blake3.sh" "$tmp/export"
printf '#!/bin/sh\nexit 0\n' > "$tmp/seed"
chmod +x "$tmp/seed"
status=0
sh "$here/blake3.sh" "$tmp/export" --seed "$tmp/seed" > "$tmp/out" 2>&1 || status=$?
if [ "$status" = 0 ] || grep -qF 'no blake3 in' "$tmp/out"; then
    echo "blake3-test.sh: accepted a generator without output" >&2
    exit 1
fi
cp "$here/blake3.sh" "$tmp/study/"
cp "$tmp/changed.txt" "$tmp/study/blake3_vectors.txt"
refused 'review the bundled' "$tmp/study/blake3.sh" "$tmp/export" --vectors "$tmp/changed.txt"
echo "$((count + 1)) refusals of blake3.sh passed"
