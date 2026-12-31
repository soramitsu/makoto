#!/bin/sh
# Freeze the deterministic columns only. Timings vary with host load.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-induction.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $# in
    0|1) KEEP="$tmp/front" sh "$root/toolchain/front/check.sh" "$seed" makotoc
         front=$tmp/front/makotoc ;;
    2) front=$2 ;;
    *) exit 2 ;;
esac
sh "$here/../hidden-build.sh" "$seed" induction_ranking "$tmp/study" "$tmp/tests"
"$tmp/tests"
mkdir "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
cp -R "$here/suggestions" "$tmp/teacher"
"$front" emit-core --std "$tmp/std" "$tmp/teacher" > "$tmp/teacher.core"
"$tmp/study" --check-guidance < "$tmp/teacher.core"
# The stored simdutf8::valid_utf8 function has repeated operands and
# branches whose executable order differs from object key order.
image="$here/../../../crates/makoto-core/tests/golden/norito.core.json"
"$tmp/study" --comparison-values 30 < "$image" > "$tmp/values"
printf '%s\n' '128 15 194 244 224 240 160 237 144 191' > "$tmp/wanted"
cmp "$tmp/wanted" "$tmp/values"
refuse() {
    expected=$1
    shift
    rc=0
    "$tmp/study" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = "$expected" && test ! -s "$tmp/out" && test -s "$tmp/err" || exit 1
}
refuse 1 --comparison-values 0 < "$image"
refuse 1 --comparison-values 30 < /dev/null
refuse 2 --comparison-values 4294967296
refuse 2 --comparison-values 30 extra
refuse 1 --check-guidance < /dev/null
refuse 2 --check-guidance 1
"$tmp/study" > "$tmp/report"
LC_ALL=C awk -F, '
    NF != 13 { exit 1 }
    NR == 1 && $13 != "median_ns" { exit 1 }
    NR > 1 && $13 !~ /^(0|[1-9][0-9]*)$/ { exit 1 }
' "$tmp/report"
cut -d, -f1-12 "$tmp/report" > "$tmp/actual"
diff -u "$here/expected.csv" "$tmp/actual"
cat "$tmp/report"
