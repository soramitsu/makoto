#!/bin/sh
# Exercise the standalone table path on private, independently replayed
# packages. The extra release and pin checks belong to this test only.
set -eu
[ "$#" = 2 ] || { echo 'usage: publish-check.sh SEED KAMOTSU' >&2; exit 2; }
case "$1" in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
case "$2" in /*) driver=$2 ;; *) driver=$PWD/$2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-publish.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
export KAMOTSU_EVIDENCE_CACHE=off
export XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/work" ELAN_HOME="$tmp/no-elan"
mkdir "$tmp/work" "$tmp/root"
sh "$here/publish-build.sh" "$seed" "$tmp/fit"
cd "$tmp/root"
call() { "$tmp/fit" "$driver" "$PWD" "$@"; }
clean() {
    test -z "$(find "$TMPDIR" -name 'exact-table-*' -print)"
    test -z "$(find . -name 'run-*' -print)"
}
refuse() {
    reason=$1
    shift
    code=0
    call "$@" </dev/null >"$tmp/out" 2>"$tmp/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || ! grep -Fq "$reason" "$tmp/err"; then
        echo "expected refusal containing '$reason' (exit $code)" >&2
        cat "$tmp/out" "$tmp/err" >&2
        exit 1
    fi
    clean
}

# The input, learn.json and stdout are recorded from revision 48cecfbf.
sed -n '1p' "$here/recorded-array.txt" >rows.json
call --examples rows.json --out rows >"$tmp/stdout"
cat rows/learn.json "$tmp/stdout" >"$tmp/actual"
sed '1d' "$here/recorded-array.txt" >"$tmp/expected"
diff -u "$tmp/expected" "$tmp/actual"
find . -print | LC_ALL=C sort >"$tmp/list"
diff -u - "$tmp/list" <<'FILES'
.
./rows
./rows.json
./rows/Kamotsu.toml
./rows/learn.json
./rows/src
./rows/src/model.mkt
./rows/src/model.spec.mkt
FILES
clean

# Output checks precede input reading. Neither a protected path nor an
# existing path may be replaced, even indirectly through a link.
cp -R rows "$tmp/saved"
for table in missing.json rows.json; do
    refuse 'invalid output rows: output must be a new directory' --examples "$table" --out rows
done
diff -r "$tmp/saved" rows
mkdir src
ln -s src alias
ln -s absent broken
for path in src/test alias/test; do
    refuse "invalid output $path: output would change the input package" --examples rows.json --out "$path"
done
refuse 'invalid output broken: output must be a new directory' --examples rows.json --out broken
test -L broken
test -L alias
test ! -e src/test

# Give the genuine verifier a stale review pin after a successful build.
refuse 'reviewed specification' --test-stale --examples rows.json --out refused
grep -Fq 'differs from' "$tmp/err"
test ! -e refused

# All eleven cases from malformed_tables_publish_nothing. The first
# number is 2^80 plus one half and the u128 overflow is 2^128.
cases=0
while IFS='|' read -r reason row; do
    cases=$((cases+1))
    printf '%s' "$row" >bad.json
    refuse "$reason" --examples bad.json --out rejected
    test ! -e rejected
done <"$here/malformed-tables.txt"
test "$cases" = 11

cp "$here/../../../examples/learn-bigint/observations.json" .
call --test-json --examples observations.json >"$tmp/record"
"$tmp/fit" --check-report "$tmp/record" "$PWD/target/learn/model-predict"
clean

# Regenerate all sixty noisy observations and use the printed budget.
"$tmp/fit" --noise-data >noisy.json
refuse 'reproduces every observation exactly' --examples noisy.json --out noisy
test ! -e noisy
limit=$(sed -n 's/.*rerun with --max-error \([0-9][0-9]*\).*/\1/p' "$tmp/err")
test -n "$limit"
call --test-json --examples noisy.json --max-error "$limit" --out noisy >"$tmp/record"
"$tmp/fit" --check-report "$tmp/record" noisy "$limit"
clean
echo "Verified standalone table publications, budget retry ($limit), and refusals"
