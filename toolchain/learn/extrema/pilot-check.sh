#!/bin/sh
# Repeat the pilot, confidence, paired and online studies and compare them
# with recorded results. pilot-check.sh SEED [--all]
# The default runs every task with 64 readings. --all also runs 256 and 512,
# which takes about 20 minutes of processor time.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
case ${2:-} in
    '') budgets=64 ;;
    --all) budgets='64 256 512' ;;
    *) echo 'usage: pilot-check.sh SEED [--all]' >&2; exit 2 ;;
esac
data=$root/crates/makoto-learn/examples/extrema/data
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extrema-pilot.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
jobs=''
for mode in pilot online lengths; do
    sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode" & jobs="$jobs $!"
done
for job in $jobs; do wait "$job"; done

# Every part is independent. Run one per processor, the longest first.
cat > "$tmp/part.sh" <<'END'
set -eu
study=$1 side=$2 budget=$3 data=$4 tmp=$5
name=$study-$side-$budget
case $study in
    lengths) "$tmp/lengths" "$side" > "$tmp/$name.out"; exit ;;
    plain) "$tmp/pilot" "$data" plain "$side" "$budget" > "$tmp/$name.csv" 2> "$tmp/$name.credit" ;;
    training) "$tmp/online" "$data" "$side" "$budget" --train > "$tmp/$name.csv" 2> "$tmp/$name.credit" ;;
    online) "$tmp/online" "$data" "$side" "$budget" --decisions "$tmp/$name.log" \
        > "$tmp/$name.csv" 2> "$tmp/$name.credit" ;;
    *) "$tmp/pilot" "$data" "$study" "$side" "$budget" --decisions "$tmp/$name.log" \
        > "$tmp/$name.csv" 2> "$tmp/$name.credit" ;;
esac
# Leave out the measured times.
sed 1d "$tmp/$name.csv" | awk -F, -v OFS=, '{ $16="-"; print }' > "$tmp/$name.rows"
END
{
    for budget in $budgets; do
        for study in online training confidence uniform sparse paired; do
            for side in max min; do echo "$study $side $budget"; done
        done
    done | sort -k3,3nr
    echo plain max 64
    for design in plain uniform sparse paired; do echo "lengths $design all"; done
} > "$tmp/parts"
xargs -P "$(getconf _NPROCESSORS_ONLN)" -n 3 sh -c \
    'sh "$1/part.sh" "$3" "$4" "$5" "$2" "$1"' part "$tmp" "$data" < "$tmp/parts"
for name in confidence-max-64 online-min-64; do
    grep -q ODC-By "$tmp/$name.credit"
    grep -q creativecommons "$tmp/$name.credit"
done

# Every row and every decision, including gains, errors and lengths.
(cd "$tmp" && cksum *.rows *.log) | sort -k3 > "$tmp/sums"
if [ "$budgets" = 64 ]; then grep -- '-64[.]' "$here/pilot.sums"; else cat "$here/pilot.sums"; fi |
    cmp - "$tmp/sums"
# The first study compared fewer methods on the same pilots.
[ "$(wc -l < "$tmp/plain-max-64.rows")" -eq 1469 ]
[ "$(grep -Fxvc -f "$tmp/confidence-max-64.rows" "$tmp/plain-max-64.rows")" -eq 0 ]

# For each length and budget, the median estimate in rows and the percentage
# of estimates within a factor of two. These are the tables in
# docs/learn-extrema-confidence.md and docs/learn-extrema-paired.md.
for design in plain uniform sparse paired; do
    sed 1d "$tmp/lengths-$design-all.out" | awk -F, -v design="$design" '
        { line=line " " $6 "/" $7 } END { print design line }'
done > "$tmp/out"
cmp "$tmp/out" - <<'END'
plain 214.069/0.00 14.810/18.75 6.852/53.91 217.191/4.30 48.641/62.89 36.383/85.16 358.849/66.02 237.827/76.17 219.663/82.03 499.831/48.44 439.857/39.06 445.577/36.33
uniform 12.000/6.25 4.000/47.27 4.000/78.52 32.000/36.72 32.000/92.97 32.000/99.22 256.000/65.62 256.000/96.88 256.000/98.83 512.000/62.50 512.000/80.86 512.000/84.77
sparse 8.000/25.78 4.000/67.97 4.000/87.50 32.000/55.47 32.000/94.14 32.000/99.61 256.000/68.75 256.000/97.27 256.000/98.83 512.000/57.81 512.000/81.64 512.000/84.38
paired 6.000/41.41 4.000/75.39 4.000/94.53 32.000/62.89 32.000/95.31 32.000/99.22 128.000/73.44 256.000/96.48 256.000/99.22 512.000/50.39 512.000/77.73 512.000/83.59
END

# Mean gap in percent of range and exact rate by ID. The tables in
# docs/learn-extrema-paired.md and docs/learn-extrema-online.md round these.
table() {
    study=$1
    methods=$2
    for name in "$tmp/$study"-*.rows; do cat "$name"; done |
        awk -F, '{ print $8, ($1 == "us" || $1 == "nz") ? "earthquakes" : $1, $2, $12, $13 }' |
        awk -v columns='kepler eeg earthquakes' -f "$here/average.awk" |
        while read -r method rest; do
            case " $methods " in *" $method "*) echo "$study $method $rest" ;; esac
        done
}
{
    for study in uniform sparse paired; do table "$study" 'fixed256 fixed1024 same_length same_length_confident'; done
    table online 'local256 local1024 coverage256 coverage1024 even256 even1024'
} > "$tmp/out"
if [ "$budgets" = 64 ]; then
    cat <<'END'
uniform fixed256 4.0150/28.68 12.9871/13.27 8.0231/25.98
uniform fixed1024 4.0055/25.34 13.1214/11.24 7.3111/24.68
uniform same_length 4.0416/27.48 13.2281/11.58 7.3164/25.28
uniform same_length_confident 4.1692/26.30 13.2180/11.73 7.3299/25.21
sparse fixed256 4.4659/27.26 13.5174/11.96 9.0607/24.43
sparse fixed1024 4.0464/25.00 13.3489/11.14 7.7126/23.76
sparse same_length 4.2003/26.55 13.4804/11.29 7.9256/23.97
sparse same_length_confident 4.2642/26.52 13.6799/10.62 7.7745/23.80
paired fixed256 5.6124/26.52 13.9786/10.84 10.6343/22.78
paired fixed1024 4.3685/23.95 13.7609/10.27 8.0056/23.48
paired same_length 4.3413/25.46 13.9174/10.10 8.1805/23.47
paired same_length_confident 4.2342/25.43 13.7587/10.32 8.0294/23.58
online local256 4.2427/24.81 13.4479/10.79 8.6760/24.58
online coverage256 4.4588/23.24 13.1836/10.59 9.0102/23.01
online even256 4.3035/26.42 12.8603/13.12 8.5950/24.44
online local1024 3.9664/22.06 13.1245/10.27 8.0523/24.11
online coverage1024 4.7136/19.99 12.6521/11.26 8.9954/22.07
online even1024 4.5713/24.41 12.8734/12.00 8.7331/22.71
END
else
    cat <<'END'
uniform fixed256 2.1383/59.16 6.9141/35.18 3.0454/48.74
uniform fixed1024 1.9951/57.16 7.0122/34.55 2.8649/47.01
uniform same_length 2.2218/58.77 7.0824/33.92 2.8237/48.79
uniform same_length_confident 2.0950/58.36 7.0074/34.68 2.8143/48.90
sparse fixed256 2.2989/58.43 7.1910/34.19 3.3921/48.05
sparse fixed1024 2.0450/56.77 7.1884/33.94 3.0307/46.44
sparse same_length 2.1928/58.04 7.2699/33.31 3.0740/47.75
sparse same_length_confident 2.3100/58.21 7.2721/33.82 2.9635/47.77
paired fixed256 2.6860/57.50 7.4754/32.99 3.9402/47.12
paired fixed1024 2.1696/55.33 7.3879/33.03 3.1193/46.21
paired same_length 2.3064/56.93 7.5274/32.18 3.1563/47.49
paired same_length_confident 2.1874/56.70 7.4229/32.89 3.0713/47.44
online local256 2.2624/57.10 7.2180/33.96 3.3277/48.48
online coverage256 2.2613/51.64 6.7654/38.75 3.7168/44.29
online even256 2.1648/54.02 6.4915/40.87 3.4773/45.40
online local1024 1.9770/55.44 7.0374/33.35 3.2044/47.04
online coverage1024 2.2900/50.69 6.4957/39.21 3.7712/43.22
online even1024 2.2145/52.46 6.5104/40.21 3.6303/43.23
END
fi | cmp - "$tmp/out"

reject() {
    status=0
    "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 2 ] && [ ! -s "$tmp/out" ] && grep -q '^usage: ' "$tmp/err"
}
reject "$tmp/pilot"
reject "$tmp/pilot" "$data"
reject "$tmp/pilot" "$data" lagged
reject "$tmp/pilot" "$data" plain max min
reject "$tmp/pilot" "$data" plain 128
reject "$tmp/pilot" "$data" plain --decisions
reject "$tmp/online"
reject "$tmp/online" "$data" max max
reject "$tmp/online" "$data" --train --train
reject "$tmp/online" "$data" 64 --decisions
reject "$tmp/lengths"
reject "$tmp/lengths" plain 5
reject "$tmp/lengths" plain 4 extra

# A refused decision file or recording stops a study before its first row.
refuse() {
    reason=$1
    shift
    status=0
    "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 1 ] && [ ! -s "$tmp/out" ] && grep -q "$reason" "$tmp/err"
}
echo kept > "$tmp/old"
refuse 'new decision file' "$tmp/pilot" "$data" plain max 64 --decisions "$tmp/old"
refuse 'new decision file' "$tmp/online" "$data" max 64 --decisions "$tmp/old"
refuse 'new decision file' "$tmp/pilot" "$data" plain max 64 --decisions "$tmp/none/new"
[ "$(cat "$tmp/old")" = kept ]
mkdir -p "$tmp/bad"
refuse malformed "$tmp/pilot" "$tmp/bad" plain max 64 --decisions "$tmp/new"
refuse malformed "$tmp/online" "$tmp/bad" max 64 --decisions "$tmp/new"
[ ! -e "$tmp/new" ]
echo "extrema pilot studies match"
