#!/bin/sh
# The trials archive was assembled in batches. Compare by identity, so the
# order of the batches and the measured search time can vary independently.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 [--compare NAME FILE.csv[.gz] | --full [NAME]]"
    echo 'NAME is trials, pools or guides. With no arguments check the archives offline.'
    echo 'Compare requires a complete CSV with the launcher header. Use - for plain stdin.'
    echo 'Full reruns the selected study or all three with minimize_big.sh (JOBS defaults to 1).'
    exit "$1"
}

mode=${1:-offline}
studies='trials pools guides'
case $mode in
    -h|--help) usage 0 ;;
    offline) [ "$#" -eq 0 ] || usage 2 >&2 ;;
    --compare) [ "$#" -eq 3 ] || usage 2 >&2 ;;
    --full)
        [ "$#" -le 2 ] || usage 2 >&2
        jobs=${JOBS:-1}
        case $jobs in 0*|*[!0-9]*) usage 2 >&2 ;; esac ;;
    *) usage 2 >&2 ;;
esac
if [ "$#" -ge 2 ]; then
    case $2 in trials|pools|guides) studies=$2 ;; *) usage 2 >&2 ;; esac
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-big-archive.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# Membership in the published grid plus unique keys and the exact count
# establishes coverage independently of both the archive and the planner.
validate() {
    awk -F, -v study="$1" '
        function fail(message) {
            print study " line " NR ": " message
            failed = 1
            exit 1
        }
        BEGIN {
            count = study == "trials" ? 18648 : (study == "pools" ? 1872 : 7104)
            budget = study == "pools" ? 64 : 256
        }
        NR == 1 {
            if ($0 != "family,bits,dimensions,case,method,calls,hit_1pct,hit_1e6,hit_exact,log2_gap,depth,escaped,search_us")
                fail("unexpected CSV header")
            next
        }
        {
            if (NF != 13 || $13 !~ /^[0-9]+$/) fail("expected 13 fields including search_us")
            key = $1 FS $2 FS $3 FS $4 FS $5
            if (seen[key]++) fail("duplicate " key)
            if ($1 ~ /^(rotated|crossed|valley|parabola|rounded|ripples)$/) {
                if ($3 == 1) fail("interaction in one dimension: " key)
            } else if ($1 !~ /^(quadratic|distance|asymmetric|kinks|waves|steps|penalty|quartic|unbounded|needle)$/)
                fail("unknown family: " key)
            if ($2 !~ /^(64|1024)$/ && !(study == "trials" && $2 ~ /^(8|128|256|4096|16384)$/))
                fail("unexpected width: " key)
            if ($3 !~ /^(1|3)$/ && !(study != "pools" && $3 ~ /^(2|5|8)$/))
                fail("unexpected dimension: " key)
            if ($4 !~ /^([0-9]|10|11)$/) fail("unexpected case: " key)
            if (study == "guides" ? $5 !~ /^(model|guided|unrelated|opposite)$/ : $5 !~ /^(random|lines|model)$/)
                fail("unexpected method: " key)
            if ($6 !~ /^[1-9][0-9]*$/ || $6 > budget) fail("invalid calls: " key)
            for (i = 7; i <= 9; i++) {
                if ($i == "") continue
                if ($i !~ /^[1-9][0-9]*$/ || $i > $6 || (i > 7 && ($(i-1) == "" || $i < $(i-1))))
                    fail("invalid threshold: " key)
            }
            if ($10 !~ /^(-?[0-9]+\.[0-9]|-inf|inf|NaN)$/ || $11 !~ /^(-1|[0-9]+)$/ || $12 !~ /^(false|true)$/)
                fail("invalid result: " key)
        }
        END {
            if (!failed && NR != count+1) fail("expected " count " data rows")
        }
    ' < "$2" >&2
    cut -d, -f1-12 < "$2" > "$tmp/fields"
    sort "$tmp/fields" > "$3"
}

compare() {
    if ! cmp -s "$1" "$2"; then
        echo 'Archive (<) and comparison (>) differ' >&2
        diff "$1" "$2" | sed -n '1,8p' >&2
        return 1
    fi
}

rerun() {
    case $1 in
        trials) set -- ;;
        pools) set -- --pool 2000 --budget 64 --bits 64,1024 --dims 1,3 ;;
        guides) set -- --methods model,guided,unrelated,opposite --bits 64,1024 ;;
    esac
    "$here/../minimize_big.sh" --csv --jobs "$jobs" "$@"
}

for study in $studies; do
    gzip -dc < "$here/$study.csv.gz" > "$tmp/reference"
    validate "$study" "$tmp/reference" "$tmp/$study"
    case $mode in
        offline) echo "$study archive coverage verified"; continue ;;
        --compare)
            case $3 in
                -) cat > "$tmp/live" ;;
                *.gz) gzip -dc < "$3" > "$tmp/live" ;;
                *) cat < "$3" > "$tmp/live" ;;
            esac ;;
        --full) rerun "$study" > "$tmp/live" ;;
    esac
    validate "$study" "$tmp/live" "$tmp/result"
    compare "$tmp/$study" "$tmp/result"
    echo "$study matched all 12 non-timing fields"
done

if [ -f "$tmp/trials" ] && [ -f "$tmp/guides" ]; then
    for study in trials guides; do
        awk -F, '$5 == "model" && ($2 == 64 || $2 == 1024)' "$tmp/$study" > "$tmp/$study.model"
    done
    compare "$tmp/trials.model" "$tmp/guides.model"
    echo 'Matched all 1776 model rows shared by trials and guides.'
fi
