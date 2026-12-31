#!/bin/sh
# The named policies are Makoto implementations. Older callers can still
# identify a version with its archived source directory. Only the two
# published file identities are inspected, never compiled or copied.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ -d "$here/archives" ]; then here=$(cd "$here/archives" && pwd -P); fi
root=$(cd "$here/../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}

revision() {
    case "$1" in
        line) echo -22 ;;
        blocks) echo -21 ;;
        adaptive) echo -20 ;;
        walsh) echo -19 ;;
        ray) echo -18 ;;
        projected) echo -17 ;;
        recovery) echo -16 ;;
        blended) echo -15 ;;
        retraced) echo -14 ;;
        review) echo -13 ;;
        wide) echo -12 ;;
        continuation) echo -11 ;;
        stalls) echo -10 ;;
        plateau) echo -9 ;;
        turns) echo -8 ;;
        recall) echo -7 ;;
        rebound) echo -6 ;;
        rescue) echo -5 ;;
        sweep) echo -4 ;;
        twins) echo -3 ;;
        ninth) echo -2 ;;
        fourlate) echo -1 ;;
        crossing) echo 0 ;;
        reconsider) echo 1 ;;
        range14) echo 2 ;;
        horizon5) echo 3 ;;
        trough7) echo 4 ;;
        bend8) echo 5 ;;
        ridge6) echo 6 ;;
        *)
            if [ ! -f "$1/minimize.rs" ] || [ ! -f "$1/minimize/block.rs" ]; then
                echo "unknown solver policy $1" >&2; exit 2
            fi
            a=$(shasum -a 256 < "$1/minimize.rs")
            b=$(shasum -a 256 < "$1/minimize/block.rs")
            name=$(awk -v a="${a%% *}" -v b="${b%% *}" '$2==a && $3==b {print $1}' "$here/studies/solvers.txt")
            [ -n "$name" ] || { echo "unrecognized solver source identities" >&2; exit 2; }
            revision "$name" ;;
    esac
}

case ${1:-} in
    revision) [ "$#" = 2 ] || exit 2; revision "$2"; exit ;;
    costs|traces|path|layout|traces-tests|path-tests|layout-tests|isolate-tests) ;;
    *) echo 'expected revision NAME, costs POLICY OUTPUT or traces|path|layout OUTPUT' >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-history.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $1 in
    costs)
        [ "$#" = 3 ] || exit 2
        [ ! -e "$3" ] && [ ! -L "$3" ] || { echo "refusing to overwrite $3" >&2; exit 1; }
        . "$here/coco/build.sh"
        sh "$root/toolchain/learn/build.sh" "$seed" "$tmp/pack" pack
        coco_costs "$here" "$tmp" "$seed" "$2"
        (set -C; cat "$tmp/costs.bin" > "$3")
        exit ;;
    layout|layout-tests)
        standard='binary64 bytes csv decimal fs mt19937 statistics'
        modules=stats
        cp "$here/compare/src/stats.mkt" "$here/compare/src/stats.spec.mkt" "$tmp/"
        cp "$here/studies/layout.mkt" "$tmp/main.mkt" ;;
    traces|traces-tests)
        standard='bytes decimal binary64 float_parse fs little_endian sha256'
        modules='number measure'
        cp "$here/summary/src/number.mkt" "$here/trace/src/measure.mkt" "$tmp/"
        cp "$here/reconsider/traces.mkt" "$tmp/main.mkt" ;;
    path|path-tests|isolate-tests)
        standard='binary64'
        modules='real point history line blocks regions schedule early later projection minimize'
        for mod in $modules; do cp "$root/toolchain/learn/$mod.mkt" "$tmp/"; done
        cp "$here/regions/previous.mkt" "$tmp/regions.mkt"
        if [ "$1" = isolate-tests ]; then
            standard='binary64 bytes fs'
            cp "$here/bend8/isolate.mkt" "$tmp/main.mkt"
        else
            cp "$here/reconsider/path.mkt" "$tmp/main.mkt"
        fi ;;
esac
[ "$#" = 2 ] || exit 2
[ ! -e "$2" ] && [ ! -L "$2" ] || { echo "refusing to overwrite $2" >&2; exit 1; }
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" $standard -- $modules > "$tmp/input"
if [ "$1" = path ]; then
    # This input covers the comparator and the exact solver modules for both policies.
    digest=$(shasum -a 256 < "$tmp/input")
    printf 'Makoto path sources SHA-256 %s\n' "${digest%% *}"
fi
"$seed" < "$tmp/input" > "$tmp/program.c"
flags=-O2
case $1 in *-tests) flags="$flags -DMAKOTO_TEST" ;; esac
if [ "${SANITIZE:-0}" = 1 ]; then flags="$flags -fsanitize=address,undefined -fno-sanitize-recover=all"; fi
"${CC:-cc}" -std=c11 $flags -Werror=return-type -Werror=incompatible-pointer-types \
    -fno-strict-aliasing -fwrapv "$tmp/program.c" -o "$2"
