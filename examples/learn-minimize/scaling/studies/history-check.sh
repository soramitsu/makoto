#!/bin/sh
# Check the seed reader against independently archived measurements.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
case ${1:-} in ''|--live) ;; *) exit 2 ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-history-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
unset STUDY_DRIVER MAKOTO_SCALE_TRACE
for mode in path traces layout isolate; do
    sh "$here/historical.sh" "$mode-tests" "$tmp/$mode-tests"
    "$tmp/$mode-tests"
done
sh "$here/historical.sh" layout "$tmp/layout"
sh "$here/historical.sh" traces "$tmp/traces"
cd "$tmp"
reject() {
    if "$@" > output 2> error; then echo "unexpected success for $*" >&2; exit 1; fi
}

for study in bend8 ridge6; do
    gzip -dc "$here/$study/isolated.csv.gz" > isolated
    ./layout 2 "$tmp/isolated" 1 > measurements
    grep -Fqx "$(sed -n "s/^$study \(Isolated builds .*\)/\1/p" "$here/studies/expected.txt")" measurements
done
sed '2s/,[0-9]*$/,0/' isolated > invalid
reject ./layout 2 invalid 1
for i in 1 2 3 4 5 6; do
    gzip -dc "$here/ridge6/load-$i.csv.gz" > archive
    ./layout 1 "$((i-1))" > plan
    tail -n +2 plan > order
    tail -n +2 archive | cut -d, -f1 | cmp - order
    cat archive >> layouts
done
./layout 2 layouts 6 > measurements
sed -n 's/^ridge6 \(Load order .*\)/\1/p; s/^ridge6 \(All six load orders .*\)/\1/p' \
    "$here/studies/expected.txt" | cmp - measurements

previous=crossing
for study in reconsider range14 horizon5 trough7 bend8 ridge6; do
    STUDY_DRIVER="$tmp/traces" "$here/study.sh" "$study" --reference > rows
    ./traces 5 > jobs
    # Check every job's dimension, instance, budget and order against the archive.
    gzip -dc "$here/$study/paths.csv.gz" > archive
    tail -n +2 archive | cut -d, -f1-3 > expected
    awk '{print $1 "," $3 "," $5}' jobs | cmp - expected
    if [ "${1:-}" = --live ]; then
        "$here/reconsider_paths.sh" --previous "$previous" --study "$study" --check-sample --out "$study.csv"
    fi
    previous=$study
done

# A known synthetic plateau with its only improvement on the final call.
head -1 rows > fixture
echo '320,16,1,32001601,Makoto,1024,1024,1,0,0.5,123,1,1,1,1,0.5,1024,123,,,,,current,1,0,0' >> fixture
mv fixture rows
{
    i=1
    while [ "$i" -lt 1024 ]; do
        printf '\000\000\000\000\000\000\360\077'
        i=$((i+1))
    done
    printf '\000\000\000\000\000\000\340\077'
} > values
./traces 6 > stream
mkdir cache
{
    printf '\223NUMPY\001\000\106\000'
    printf '%-69s\n' "{'descr': '<f8', 'fortran_order': False, 'shape': (1024,), }"
    cat values
} > cache/320_1.npy
./traces 7 > cached
cmp cached stream
echo 0 > changes
./traces 8 > report
digest=$(shasum -a 256 < values)
grep -Fqx "320,1,1024,${digest%% *},0" report
printf x >> cache/320_1.npy
reject ./traces 7
printf x >> values
reject ./traces 6
echo 1025 > changes
reject ./traces 8
echo 0 > changes
printf x >> stream
reject ./traces 8
echo "Historical path and timing checks passed"
