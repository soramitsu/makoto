#!/bin/sh
# Print the Markdown tables for one or more minimize_big --csv runs.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 [--seed PATH] [FILE.csv[.gz] ...]"
    echo "With no files, report big/trials.csv.gz, big/guides.csv.gz and big/pools.csv.gz."
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage 0 ;;
        --seed)
            [ "$#" -ge 2 ] || usage 2 >&2
            export MAKOTO_SEED=$2
            shift 2 ;;
        --kamotsu)
            [ "$#" -ge 2 ] || usage 2 >&2
            echo "using the self-hosted MAKOTO_SEED, ignoring --kamotsu" >&2
            shift 2 ;;
        --) shift; break ;;
        --*) usage 2 >&2 ;;
        *) break ;;
    esac
done
if [ "$#" -eq 0 ]; then
    set -- "$here/big/trials.csv.gz" "$here/big/guides.csv.gz" "$here/big/pools.csv.gz"
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/big-report.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/big/report/build.sh" "$tmp"
for file in "$@"; do
    case $file in
        *.gz) gzip -cd < "$file" > "$tmp/input.csv"; source=$tmp/input.csv ;;
        -) cat > "$tmp/input.csv"; source=$tmp/input.csv ;;
        *) source=$file ;;
    esac
    "$tmp/target/debug/big_report" "$source" "${file##*/}"
done
