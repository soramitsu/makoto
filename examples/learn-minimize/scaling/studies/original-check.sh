#!/bin/sh
# Compare fresh COCO observations against the original study CSVs.
# Use the Python environment from scaling/requirements.txt and the Makoto seed.
set -efu
[ "$#" = 0 ] || { echo "usage: original-check.sh" >&2; exit 2; }
unset PYTHONPATH
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
seed=${MAKOTO_SEED:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-original.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

. "$here/coco/build.sh"
sh "$here/build-results.sh" "$tmp"
coco_plan "$here" "$tmp" coco
coco_compile "$here" "$tmp"
# The first policies passed integer grid indices to the host. Blended
# switched to the box callback, so that pair exercises both interfaces.
abi=grid
for name in line blocks adaptive walsh ray projected recovery blended retraced review wide continuation; do
    if [ "$name" = blended ]; then abi=box; fi
    sh "$here/coco/solver.sh" "$seed" "$tmp/$name.so" "$name" "$abi"
done
cd "$tmp"

single() (
    # Before paired CSVs, each policy had its own 22-column archive.
    # Compare each side separately. Rows were saved in worker completion order.
    policy=$1 side=$2
    if [ "$policy" = line ]; then policy=baseline; fi
    gzip -dc < "$here/$policy/$archive.csv.gz" > saved
    awk -F, '
        NR==FNR {want[$1,$2,$3]=1; next}
        $5=="Makoto" && (($1,$2,$3) in want) {if (NF!=22) exit 1; print}
    ' selection saved > expected
    [ "$(wc -l < expected)" -eq "$count" ]
    awk -F, -v side="$side" '$23==side {print}' measured > actual
    fields=1-10,12-17,19,21
    cut -d, -f"$fields" expected > archived
    cut -d, -f"$fields" actual > observed
    LC_ALL=C sort archived > sorted-archive
    LC_ALL=C sort observed > sorted-result
    diff -u sorted-archive sorted-result
)

check() (
    previous=$1 current=$2 archive=$3
    shift 3
    # The budget is followed by the dimension, function and instance
    # counts, then the three lists for the Makoto case planner.
    count=$(($2 * $3 * $4))
    echo "Checking $previous and $current against $archive.csv.gz"
    # Plan independently of the saved rows. One complete repeat includes
    # both policies in the original order, plus one warmup per library.
    ./scale_results 7 1 0 "$@" > selection
    [ "$count" -gt 0 ] && [ "$(wc -l < selection)" -eq "$count" ] || exit 1
    ./coco_plan 1 selection 1 0 > plan
    cut -d' ' -f2- plan > commands
    mkdir trial
    ./coco-record jobs trial "./$previous.so" "./$current.so" normal < commands > jobs
    complete=no
    while read -r key args; do
        if [ "$key" = done ]; then complete=yes; break; fi
        # The host emits numeric arguments for the checked Makoto scorer.
        # shellcheck disable=SC2086
        ./scale_results $args < "trial/$key.bin" > result
        if [ "$key" -ge 2 ]; then cat result; fi
    done < jobs > measured
    [ "$complete" = yes ]
    rm -rf trial

    # Compare every available field except duration_us, us50, us90 and
    # us99, without rounding. Blended introduced the two prefix counts.
    case $archive in
        trials|scaled)
            single "$previous" previous
            single "$current" current
            exit 0 ;;
    esac
    case $current in
        adaptive|walsh|ray|projected|recovery) width=24 ;;
        *) width=26 ;;
    esac
    gzip -dc < "$here/$archive.csv.gz" > saved
    awk -F, -v width="$width" '
        NR==FNR {want[$1,$2,$3]=1; next}
        $24==1 && (($1,$2,$3) in want) {if (NF!=width) exit 1; print}
    ' selection saved > expected
    [ "$(wc -l < expected)" -eq "$((2 * count))" ]
    fields=1-10,12-17,19,21,23-$width
    cut -d, -f"$fields" expected > archived
    cut -d, -f"$fields" measured > observed
    diff -u archived observed
)

# The original line search examines the entire history on each axis.
# Use two of its fixed-budget successes lost by the first block search.
check line blocks trials 1024 1 1 1 20 15 11
check line blocks trials 1024 1 1 1 80 16 12

# Check the fixed-budget losses in regressions.md and their subsequent
# recoveries, plus two 2,048-call cases per pair from the scaled archives.
previous=blocks
for current in adaptive walsh ray projected; do
    check "$previous" "$current" scaled 2048 1 2 1 640 7 16 13
    case $current in
        adaptive) check blocks adaptive adaptive/paired 1024 2 2 2 20 80 15 18 11 14 ;;
        walsh|ray)
            check "$previous" "$current" "$current/paired" 1024 1 3 2 40 3 7 23 12 13
            check "$previous" "$current" "$current/paired" 1024 1 1 5 80 16 11 12 13 14 15
            check "$previous" "$current" "$current/paired" 1024 1 1 1 160 23 14 ;;
        projected) check ray projected projected/paired 1024 2 1 5 320 640 16 11 12 13 14 15 ;;
    esac
    previous=$current
done

# Small and medium boxes cover the line search and the block search
# separately from the 320D and 640D switches below.
previous=projected
for current in recovery blended retraced review wide continuation; do
    case $current in
        review) archive=paired ;;
        wide|continuation) archive=$current/main ;;
        *) archive=$current/paired ;;
    esac
    check "$previous" "$current" "$archive" 1024 4 3 1 20 40 80 160 1 9 24 11
    previous=$current
done

weierstrass() (
    previous=$1 current=$2 archive=$3 d=$4
    shift 4
    check "$previous" "$current" "$archive" "$((16 * d / 5))" 1 1 "$#" "$d" 16 "$@"
)

# The original recoveries in regressions.md. The review of instances 400
# and 416 was published in the scaling directory between Retraced and Wide.
weierstrass projected recovery recovery/holdout 320 89 132
weierstrass projected recovery recovery/holdout 640 105 127
weierstrass recovery blended blended/audit 640 230 302
weierstrass blended retraced retraced/audit 640 385
weierstrass retraced review audit 640 400 416

# The seven original Wide recoveries and all 24 Continuation recoveries.
weierstrass review wide wide/weier-a 640 440 446 468 472 476
weierstrass review wide wide/weier-b 640 1038 1040
weierstrass wide continuation continuation/weier-b 320 975 981
weierstrass wide continuation continuation/weier-a 640 513
weierstrass wide continuation continuation/weier-b 640 \
    601 646 651 719 739 767 796 823 834 843 856 863 879 889 891 893 \
    896 943 944 1073 1098
echo "All 164 comparisons from Line through Continuation matched both sides of the archives"
