#!/bin/sh
# Check the public API, all reference transcripts and the emitted functions.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-memory.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" memory "$tmp/study" "$tmp/tests"
"$tmp/tests"
"$tmp/study" > "$tmp/report"
diff -u "$here/expected.txt" "$tmp/report"

# Frozen independently of the learner. Cover full rows, signed offsets,
# child order and query order, including repeated intervention calls.
for name in calls parameters checks; do
    "$tmp/study" --"$name" > "$tmp/$name"
done
(cd "$tmp" && cksum calls parameters checks) > "$tmp/sums"
diff -u - "$tmp/sums" <<'SUMS'
139369668 531564 calls
2880585159 86281 parameters
4219648611 905990 checks
SUMS

reject() {
    status=0
    "$tmp/study" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    test "$status" = 2 && test ! -s "$tmp/out" && grep -q '^usage: memory ' "$tmp/err"
}
reject ''
reject --checks-extra
reject --expressions-with-extra-characters
reject --calls --parameters

mkdir "$tmp/src"
cp "$here/generated.mkt" "$tmp/src/main.mkt"
"$tmp/study" --expressions >> "$tmp/src/main.mkt"
modules=$(sed -n 's/^mod \([a-z_]*\);$/\1/p' "$here/generated.mkt")
for name in $modules; do cp "$here/$name.mkt" "$tmp/src/"; done
# shellcheck disable=SC2086
sh "$here/../../input.sh" "$tmp/src" $modules > "$tmp/generated.mkt"
"$seed" < "$tmp/generated.mkt" > "$tmp/program.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/program.c" -o "$tmp/program"
"$tmp/program" > "$tmp/panels"
(cd "$tmp" && cksum panels) > "$tmp/validation"
printf '2784131862 862128 panels\n' | diff -u - "$tmp/validation"
cat "$tmp/report"
