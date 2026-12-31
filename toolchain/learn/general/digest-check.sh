#!/bin/sh
# Compare the two builds with host hashes of independently serialized rows.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tools=${1:-$root/target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/check-digests.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
calibration=$root/examples/learn-general/calibration.json

hash() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -d' ' -f1
    else shasum -a 256 | cut -d' ' -f1
    fi
}

source_hash() {
    { printf 'makoto.source.v1\000'; cat "$1"; } | hash
}

expect_labels() {
    printf ',"rows_digest":"sha256:%s","labels_digest":"sha256:%s","examples_digest":"sha256:%s"\n' \
        "$(source_hash "$1")" "$(source_hash "$2")" "$(source_hash "$3")"
}

reject() {
    rc=0
    "$tool" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" -ne 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/err" ]; then
        echo "expected a clean rejection for $*" >&2
        exit 1
    fi
}

# Row and label hashes use compact matrices even for one coordinate.
# A whitespace change only affects the raw table identity.
jq -r '.[] | join(" ")' "$calibration" > "$tmp/lines"
jq -cj 'map([.[0]])' "$calibration" > "$tmp/x"
jq -cj 'map([.[1]])' "$calibration" > "$tmp/y"
jq -c . "$calibration" > "$tmp/compact"
expect_labels "$tmp/x" "$tmp/y" "$calibration" > "$tmp/pins"
expect_labels "$tmp/x" "$tmp/y" "$tmp/compact" > "$tmp/other"
if cmp -s "$tmp/pins" "$tmp/other"; then exit 1; fi
test "$(source_hash "$tmp/x")" = b29314e3bac06af4e34cbc98f4404636a128f3c1e150a6d6ebc8ac29ace308e5
test "$(source_hash "$tmp/y")" = 3fee5193200e402c89453aa23482a235e918f87b29bf08520d577b4686276e84
test "$(source_hash "$calibration")" = e9dbb1bdb60200605d6d046c5911627299a1a6d64c65c78e8d82aa2ef82e4c1f
printf ',"rows_digest":"sha256:%s"\n' "$(source_hash "$tmp/x")" > "$tmp/teacher"

printf '%s\n' '[[[-2147483648,4294967295,true],[4,-5]],[[0,9,false],[-7,0]]]' > "$tmp/pairs"
printf '%s\n' '-2147483648 4294967295 1 4 -5' '0 9 0 -7 0' > "$tmp/wide"
printf '%s' '[[-2147483648,4294967295,1],[0,9,0]]' > "$tmp/wide-x"
printf '%s' '[[4,-5],[-7,0]]' > "$tmp/wide-y"
expect_labels "$tmp/wide-x" "$tmp/wide-y" "$tmp/pairs" > "$tmp/wide-pins"

# Exercise both dimension limits without a large checked-in table.
awk 'BEGIN {
    for (i = 0; i < 65536; i++) {
        printf "%d", i
        for (j = 1; j < 24; j++) printf " -2147483648"
        print ""
    }
}' > "$tmp/full"
awk 'BEGIN { printf "[" }
    { printf "%s[%s", (NR > 1 ? "," : ""), $1
      for (i = 2; i <= 16; i++) printf ",%s", $i
      printf "]" }
    END { printf "]" }' "$tmp/full" > "$tmp/full-x"
printf ',"rows_digest":"sha256:%s"\n' "$(source_hash "$tmp/full-x")" > "$tmp/full-pin"
awk 'BEGIN { for (i = 0; i < 65537; i++) print i, 0 }' > "$tmp/many"
ln -s "$calibration" "$tmp/link"
: > "$tmp/empty"
dd if=/dev/zero of="$tmp/large" bs=1 count=1 seek=16777216 2>/dev/null

for kind in seed checked; do
    tool=$tmp/digests-$kind
    sh "$here/../plane/build.sh" "$tools/makoto-$kind" "$tool" general-digests
    "$tool" 1 "$calibration" < "$tmp/lines" > "$tmp/out"
    cmp "$tmp/pins" "$tmp/out"
    "$tool" 1 "$tmp/compact" < "$tmp/lines" > "$tmp/out"
    cmp "$tmp/other" "$tmp/out"
    "$tool" 1 < "$tmp/lines" > "$tmp/out"
    cmp "$tmp/teacher" "$tmp/out"
    "$tool" 2 "$tmp/pairs" < "$tmp/wide" > "$tmp/out"
    cmp "$tmp/wide-pins" "$tmp/out"
    "$tool" 8 < "$tmp/full" > "$tmp/out"
    cmp "$tmp/full-pin" "$tmp/out"
    reject < "$tmp/lines"
    for count in 0 9 01 -1 2; do reject "$count" < "$tmp/lines"; done
    reject 1 "$calibration" extra < "$tmp/lines"
    for file in link missing empty large; do reject 1 "$tmp/$file" < "$tmp/lines"; done
    reject 1 < "$tmp/many"
    for data in '' '\n' '0 1' '0 1\n2 3 4\n' '1 0\n\n' '1 0 \n' '1  0\n' '1\t0\n' \
        '1 0\r\n' '1 +1\n' '1 -0\n' '1 01\n' '1 0.5\n' '1 a\n' '- 1\n' \
        '-2147483649 0\n' '0 4294967296\n' '0 123456789012\n' \
        '1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 0\n'
    do
        printf '%b' "$data" > "$tmp/bad"
        reject 1 < "$tmp/bad"
    done
    echo "$kind matched row, label and file hashes and rejected malformed observations"
done
