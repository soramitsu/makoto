#!/bin/sh
# Replay the scalar checks on a synthetic ledger with Z3.
# usage: test.sh [EXECUTABLE]
# The readers named in tools.sh are built with Kamotsu unless their
# environment variables name finished builds.
set -eu
# Outside POSIX mode bash clears errexit inside a command substitution.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
. "$here/tools.sh"
if test "$#" = 1; then SCALAR_SUFFIX=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1"); fi
SCALAR_SUFFIX=${SCALAR_SUFFIX:-$(tool scalar_suffix)}
VECTOR_PATHS=${VECTOR_PATHS:-$(tool vector_paths)}
VECTOR_CHECKS=${VECTOR_CHECKS:-$(tool vector_checks)}
SUFFIX_RESULTS=${SUFFIX_RESULTS:-$(tool suffix_results)}
PATH_SCHEDULE=${PATH_SCHEDULE:-$(tool path_schedule)}
# export would hide the status of a failed build.
export SCALAR_SUFFIX VECTOR_PATHS VECTOR_CHECKS SUFFIX_RESULTS PATH_SCHEDULE
host=$here/../vector_scalar.sh

# The observations on single instructions and states, checked against the
# recorded answers of the three readers.
sh "$host" --controls >"$dir/out"
{ cat "$here/../vector_paths/fixtures/scalar.json"; echo; } | cmp "$dir/out" -
sh "$host" --result --controls >"$dir/out"
{ cat "$here/../vector_checks/fixtures/result.json"; echo; } | cmp "$dir/out" -
sh "$host" --selector --controls >"$dir/out"
{ cat "$here/../vector_checks/fixtures/selector.json"; echo; } | cmp "$dir/out" -

# Whole runs with every edit. The reports come from vector_scalar.py.
work=$dir/work
mkdir "$work"
gzip -dc "$here/fixtures/ledger.gz" >"$dir/code"
printf 'selector fixture' >"$work/image"
tail -c 1688 "$dir/code" >"$work/batch"
echo '4295248336 4295252432 slices' >"$work/place"
version=$("${Z3:-z3}" --version | sed -e 's/^Z3 version //' -e 's/ .*//')
for suite in access result selector; do
    head -c 6108 "$dir/code" >"$work/scalar"
    sh "$here/check.sh" "$suite" "$work" --mutations >"$dir/out"
    sed "s/\"solver\": \"5.5.0\"/\"solver\": \"$version\"/" "$here/fixtures/$suite.json" >"$dir/report"
    cmp "$dir/out" "$dir/report"
done

# Changed words must be refused for the recorded reason.
refused() {
    reason=$1
    shift
    if "$@" >"$dir/out" 2>"$dir/said"; then echo "accepted: $*" >&2; exit 1; fi
    test ! -s "$dir/out"
    test "$(cat "$dir/said")" = "$reason" || { echo "expected: $reason" >&2; cat "$dir/said" >&2; exit 1; }
}
count=0
while read -r suite pc word reason; do
    head -c 6108 "$dir/code" >"$work/scalar"
    a=${word%??????} b=${word#??} c=${word#????} d=${word#??????}
    printf "$(printf '\\%03o\\%03o\\%03o\\%03o' "0x$d" "0x${c%??}" "0x${b%????}" "0x$a")" |
        dd of="$work/scalar" bs=4 seek="$pc" count=1 conv=notrunc 2>/dev/null
    refused "$reason" sh "$here/check.sh" "$suite" "$work"
    count=$((count+1))
done <"$here/fixtures/refusals.txt"
test "$count" = 12

# A call to another address and a batch outside the two pinned images.
head -c 6108 "$dir/code" >"$work/scalar"
echo '4295248336 4295252436 slices' >"$work/place"
refused 'scalar call or return address' sh "$here/check.sh" access "$work"
gzip -dc "$here/../vector_checks/fixtures/bodies.gz" >"$dir/bodies"
refused 'wrong grouped batch' "$SCALAR_SUFFIX" bodies chain "$dir/bodies"

# The counts of two retained reports, and files that are no image.
test "$("$SCALAR_SUFFIX" retained "$here/fixtures/access.json" "$here/fixtures/access.json")" = \
    '[[1527,1055,472,18,54,49],[1527,1055,472,18,54,49]]'
ln -s code "$dir/link"
refused 'grouped image' sh "$host" --kind chain --image "$dir/link"
refused 'grouped image' sh "$host" --kind chain --image "$dir/none"
head -c 1048577 /dev/zero >"$dir/large"
refused 'grouped image' sh "$host" --kind slices --image "$dir/large"
# The host finds both functions by the ends of their names. This stand-in
# for the image reader keeps the request.
printf '%s\n' '#!/bin/sh' 'cp "$3" "$NAMES"' 'echo "no function" >&2' 'exit 1' >"$dir/reader"
chmod +x "$dir/reader"
refused 'no function' env NAMES="$dir/names" MACHO_IMAGE="$dir/reader" sh "$host" --kind chain --image "$dir/code"
test "$(cat "$dir/names")" = \
    '["*_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","*_mk_fn7"]'
for words in '' '--kind chain' '--image x' '--kind other --image x' '--controls --kind chain --image x' '--result --selector --controls'; do
    status=0
    sh "$host" $words >"$dir/out" 2>"$dir/said" || status=$?
    test "$status" = 2
    test ! -s "$dir/out"
done
echo 'Checked 36 observations, 3 reports with 31 edits and 12 changed words.'
finished=yes
