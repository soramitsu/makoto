#!/bin/sh
# Measure one emitted reconciliation library against the independent
# references and keep every input, trial and expected total.
# usage: study.sh [--samples N] [--pairs N] [--references "NAME..."]
#                 [--against KERNEL.c] [--boundaries] KERNEL.c OUT
# --samples sets the pairs per chain and mix, a multiple of twelve
# (default 120). --pairs sets the bounded caller blocks (default 40).
# --against adds a direct comparison with a second kernel in both link
# orders. --boundaries stops before any timing.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { sed -n '4,5s/^# //p' "$0" >&2; exit 2; }
samples=120 pairs=40 references='original difference delta valid-first' against= only=
while [ "$#" -gt 0 ]; do
    case $1 in
        --samples) [ "$#" -ge 2 ] || usage; samples=$2; shift ;;
        --pairs) [ "$#" -ge 2 ] || usage; pairs=$2; shift ;;
        --references) [ "$#" -ge 2 ] || usage; references=$2; shift ;;
        --against) [ "$#" -ge 2 ] && [ -f "$2" ] || usage; against=$2; shift ;;
        --boundaries) only=1 ;;
        --*) usage ;;
        *) break ;;
    esac
    shift
done
[ "$#" -eq 2 ] && [ -f "$1" ] || usage
for n in "$samples" "$pairs"; do
    case $n in ''|0*|*[!0-9]*|????*) usage ;; esac
done
[ $((samples % 12)) -eq 0 ] && [ $((pairs % 4)) -eq 0 ] && [ "$pairs" -ge 8 ] && [ "$pairs" -le 120 ] || usage
[ -n "$references" ] || usage
for reference in $references; do
    case $reference in
        original|matched|headroom|local|difference|delta|valid-first) ;;
        *) echo "unknown reference $reference" >&2; exit 2 ;;
    esac
done
kernel=$1
mkdir "$2"
out=$(CDPATH='' cd -- "$2" && pwd -P)
hash() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
pin() {
    got=$(hash < "$2" | cut -c1-64)
    [ "$got" = "$1" ] || { echo "$2: expected $1, got $got" >&2; exit 1; }
}

cp "$kernel" "$out/kernel.c"
sh "$here/kernel.sh" "$out/kernel.c" "$out/kernel.o"
sh "$here/build.sh" "$out/measure" "$out/kernel.o"
mkdir "$out/driver"
cp "$here"/*.mkt "$here"/*.sh "$here"/*.awk "$here"/*.c "$here"/*.h "$out/driver/"
if [ -n "$against" ]; then
    cp "$against" "$out/second.c"
    sh "$here/kernel.sh" --second "$out/second.c" "$out/second.o"
    sh "$here/build.sh" --second "$out/second.o" "$out/first-linked" "$out/kernel.o"
    # Swapping the objects changes the link order and keeps both roles.
    sh "$here/build.sh" --second "$out/kernel.o" "$out/second-linked" "$out/second.o"
fi
{
    uname -srm
    ${CC:-cc} --version | sed -n 1p
    sysctl -n machdep.cpu.brand_string 2>/dev/null || sed -n 's/^model name[^:]*: //p' /proc/cpuinfo | sed -n 1p
} > "$out/host"

# Correctness first. No timing starts with a wrong total.
cd "$out"
mkdir checks
./measure check > checks/check
./measure million > checks/million
for reference in $references; do
    ./measure decisions "$reference" > "checks/decisions-$reference"
    case $reference in
        headroom|local|difference|delta) ./measure capacity "$reference" > "checks/capacity-$reference" ;;
    esac
    case $reference in
        delta|valid-first) ./measure selector "$reference" > "checks/selector-$reference" ;;
    esac
done
./measure publication original > checks/publication
./measure holdouts difference > checks/holdouts
pin 4b56b60292239c7757d378044167cb7d1d10168004d3f2b107ba16e1426b3a88 checks/publication
pin 388cd4395b657638253688c91ef45a26c3565598413727008cdad01bab92ad8a checks/holdouts
echo 'All boundary checks passed.'

timed() {
    name=$1
    shift
    { printf 'before '; uptime; } >> load
    "$@" > "$name.log"
    { printf 'after %s ' "$name"; uptime; } >> load
}
distribution() {
    pin bd07607de7d2ccf4126ebf6907dbf460f6618b6a9be586857136ed048f49d84b "$1"
}
if [ -z "$only" ]; then
    image=$(hash < measure)
    for reference in $references; do
        mkdir "$reference"
        for round in first repeat; do
            timed "$reference/$round-chain" ./measure chain "$samples" "$reference" "$reference/$round-chain.csv"
            timed "$reference/$round-mixes" ./measure mixes "$samples" "$reference" \
                "$reference/$round-prefixes.csv" "$reference/$round-mixes.csv"
            distribution "$reference/$round-prefixes.csv"
        done
        timed "$reference/seeds" ./measure seeds "$samples" "$reference" \
            "$reference/seed-prefixes.csv" "$reference/seeds.csv"
        pin af25e452034b735d61a353eaf3a868a2ef50ab8d261ca732a7cd62c8eb271900 "$reference/seed-prefixes.csv"
        timed "$reference/projected" ./measure projected "$pairs" "$reference" \
            "$reference/elapsed.csv" "$reference/cpu.csv"
    done
    [ "$(hash < measure)" = "$image" ] || { echo 'the program changed during the study' >&2; exit 1; }
    if [ -n "$against" ]; then
        mkdir direct
        timed direct/first-linked ./first-linked mixes "$samples" second direct/first-prefixes.csv direct/first-mixes.csv
        timed direct/second-linked ./second-linked mixes "$samples" second direct/second-prefixes.csv direct/second-mixes.csv
        distribution direct/first-prefixes.csv
        distribution direct/second-prefixes.csv
    fi
fi
find . -type f ! -name manifest | LC_ALL=C sort | while read -r file; do hash "$file"; done > manifest
echo "Wrote $out"
