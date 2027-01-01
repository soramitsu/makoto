#!/bin/sh
# Compare complete ordered goal lists on the same locked library closure.
set -eu
export LC_ALL=C
if [ "$#" -ne 3 ]; then
    echo "usage: $0 DERIVE DRIVER KIT" >&2
    exit 2
fi
derive=$1
driver=$2
kit=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-torii.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$kit/libraries/iroha_torii_shared
"$driver" lock "$pkg" > "$work/lock"
cmp "$work/lock" "$kit/locks/iroha_torii_shared"
for v in 40 56; do
    case "$v" in
        40) count=168; revision=242;;
        56) count=57; revision=274;;
    esac
    pin=$pins/torii-v$v.pin
    read -r model archive source ordinary published total < "$pin"
    test "$model" = "makoto-source-model/$v"
    test "$archive" = "archive-coverage-v$revision"
    test "$total" = 3693
    printf 'makoto-seed/1 %s\n' "$source" | cmp - "$work/lock"
    printf '%s %s %s\n' "$source" "$ordinary" "$published" > "$work/identity$v"
    rc=0
    "$derive" "source-model-v$v" "$pkg" "$pin" > "$work/report" || rc=$?
    test "$rc" = 3
    grep -q "^total $total .* open $count$" "$work/report"
    grep '^open ' "$work/report" > "$work/open$v"
    cmp "$work/open$v" "$pins/torii-v$v.open"
    test "$(sort -u "$work/open$v" | wc -l)" -eq "$count"
done
cmp "$work/identity40" "$work/identity56"
awk 'NR == FNR { old[$0] = 1; next } !($0 in old) { print "Reopened: " $0; failed = 1 }
    END { exit failed }' "$work/open40" "$work/open56"
echo 'Checked all 3,693 Torii goals. Model 56 closes 111 additional goals and reopens none.'
