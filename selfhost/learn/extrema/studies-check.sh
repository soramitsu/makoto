#!/bin/sh
# Repeat the four studies on held-out stars, people and earthquakes, and
# compare them with their published tables. check.sh covers the rest.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/selfhost/makoto-seed}
data=$root/crates/makoto-learn/examples/extrema/data
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extrema-studies.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
jobs=''
for mode in transfer multiscale earthquakes cross_domain; do
    sh "$here/build.sh" "$seed" "$tmp/$mode" "$mode" & jobs="$jobs $!"
done
for job in $jobs; do wait "$job"; done

# Each part of a study is independent of the others.
jobs=''
run() {
    name=$1
    shift
    "$tmp/$@" > "$tmp/$name.csv" 2> "$tmp/$name.credit" &
    jobs="$jobs $!"
}
for part in kepler eeg parkfield; do run "transfer-$part" transfer "$data" "$part"; done
for part in kepler eeg; do run "multiscale-$part" multiscale "$data" "$part"; done
for part in max min; do
    run "quakes-$part" earthquakes "$data" "$part"
    run "cross-$part" cross_domain "$data" "$part"
    run "strides-$part" cross_domain "$data" "$part" --strides
done
for job in $jobs; do wait "$job"; done
for name in transfer-eeg multiscale-eeg cross-max strides-min; do grep -q ODC-By "$tmp/$name.credit"; done
for name in quakes-max cross-min; do grep -q creativecommons "$tmp/$name.credit"; done

# The rows of a study in a fixed order without their times, which are in the
# given column.
rows() {
    column=$1
    shift
    for name do sed 1d "$tmp/$name.csv"; done |
        awk -F, -v OFS=, -v skip="$column" '{ $skip="-"; print }'
}
rows 16 transfer-kepler transfer-eeg transfer-parkfield > "$tmp/transfer.rows"
rows 16 multiscale-kepler multiscale-eeg > "$tmp/multiscale.rows"
rows 17 quakes-max quakes-min > "$tmp/quakes.rows"
rows 16 cross-max cross-min > "$tmp/cross.rows"
rows 16 strides-max strides-min > "$tmp/strides.rows"

# Input lines hold a method, a column, an ID, a gap in percent of range and
# an exact rate. Average within each ID first, then give every ID one vote.
cat > "$tmp/average.awk" <<'END'
{
    key=$1 " " $2 " " $3
    if (!(key in rows)) {
        group[key]=$1 " " $2
        ids[$1 " " $2]++
        if (!($1 in seen)) { seen[$1]=1; name[++methods]=$1 }
    }
    rows[key]++; gap[key]+=$4; exact[key]+=$5
}
END {
    for (key in rows) { gaps[group[key]]+=gap[key]/rows[key]; hits[group[key]]+=exact[key]/rows[key] }
    count=split(columns, column, " ")
    for (i=1; i<=methods; i++) {
        line=name[i]
        for (c=1; c<=count; c++) {
            key=name[i] " " column[c]
            line=line sprintf(" %.4f/%.2f", gaps[key]/ids[key], hits[key]/ids[key])
        }
        print line
    }
}
END
average() { awk -v columns="$1" -f "$tmp/average.awk"; }

# Every table below rounds to the figures in docs/learn-extrema-*.md.
awk -F, '$2 != "array" { print $9, $1 $3, $4, $13, $14 }' "$tmp/transfer.rows" |
    average 'keplertrain keplertest parkfieldtrain parkfieldtest eegtrain eegtest' > "$tmp/out"
cmp "$tmp/out" - <<'END'
uniform 4.2851/5.31 4.2851/5.31 18.3935/1.35 18.3935/1.35 13.8959/3.12 13.8959/3.12
stratified 4.1149/5.60 4.1149/5.60 17.9130/1.10 17.9130/1.10 13.5638/3.14 13.5638/3.14
refined 3.0633/37.92 3.0633/37.92 14.2464/20.09 14.2464/20.09 8.5010/27.25 8.5010/27.25
region 3.2581/9.99 4.1414/6.61 14.8159/2.82 14.8729/2.85 12.7362/4.56 14.2261/3.13
lag 2.9204/38.15 2.9224/37.27 14.5249/16.78 14.4473/17.12 8.8864/17.75 8.9985/18.58
combined 2.2464/46.02 2.9289/38.11 10.9898/25.94 10.9959/25.46 8.3097/20.83 9.1813/19.07
tiebreak 2.8912/38.62 2.9541/37.28 14.5000/17.04 14.4353/17.29 8.8668/17.88 9.0066/18.68
END
# Peaks at the 12 array stations, with neighbors in training and without.
awk -F, '$3 == "test" && $4 ~ /^UPSAR/ && $7 == "Max" && ($9 == "refined" || $9 == "combined") {
    print $8 $9, ($2 == "array" ? "far" : "near"), $4, $13, $14 }' "$tmp/transfer.rows" |
    average 'near far' > "$tmp/out"
cmp "$tmp/out" - <<'END'
64refined 51.2954/3.05 51.2954/3.05
64combined 42.9601/5.12 52.2861/1.32
256refined 27.6809/19.88 27.6809/19.88
256combined 21.2455/28.14 31.5355/10.89
512refined 16.8584/39.77 16.8584/39.77
512combined 11.3661/51.73 22.6523/24.01
END

awk -F, '{ print $9, $1 $3, $4, $13, $14 }' "$tmp/multiscale.rows" |
    average 'keplertrain keplertest eegtrain eegtest' > "$tmp/out"
cmp "$tmp/out" - <<'END'
refined 3.0633/37.92 3.0633/37.92 8.5010/27.25 8.5010/27.25
tuned 3.0270/37.33 3.6362/36.53 8.5075/27.19 8.5828/26.76
fixed 2.7913/55.30 2.7913/55.30 8.3766/30.25 8.3766/30.25
multiscale 2.1392/57.39 2.2777/56.27 7.1546/35.24 7.3025/34.52
END

awk -F, '{ print $9, $1 $7, $2, $13, $14 }' "$tmp/quakes.rows" |
    average 'usMax nzMax usMin nzMin' > "$tmp/out"
cmp "$tmp/out" - <<'END'
uniform 36.1775/2.68 36.1972/4.58 0.1235/2.28 0.1689/6.60
stratified 33.8533/2.52 35.0309/4.79 0.1125/2.86 0.1685/7.01
refined 24.4254/37.33 20.4611/32.26 0.0640/13.03 0.1372/11.31
region 28.6677/4.81 32.1102/7.24 0.0846/4.75 0.1429/10.49
lag 23.8046/37.91 17.9049/44.88 0.0798/7.87 0.1364/10.63
combined 17.0914/49.33 15.3178/50.28 0.0525/12.49 0.1230/14.31
tiebreak 23.7366/38.09 17.8498/45.21 0.0758/8.77 0.1362/10.78
tuned 24.3518/37.15 21.1143/31.55 0.0649/15.49 0.1275/15.60
fixed 16.5512/64.31 16.6111/57.36 0.0604/24.51 0.1095/18.49
multiscale 9.4976/74.93 10.6915/66.57 0.0515/23.72 0.1118/17.13
END
awk -F, '$7 == "Max" && ($9 == "refined" || $9 == "multiscale") { print $9 $8, $1, $2, $13, $14 }' \
    "$tmp/quakes.rows" | average 'us nz' > "$tmp/out"
cmp "$tmp/out" - <<'END'
refined64 45.3604/7.63 39.4177/7.07
multiscale64 24.7534/40.70 28.3509/22.08
refined256 19.1488/39.58 15.2095/32.87
multiscale256 3.0927/87.36 3.1306/82.92
refined512 8.7671/64.79 6.7561/56.85
multiscale512 0.6465/96.73 0.5929/94.69
END

fields() { awk -F, '{ print $8, ($1 == "us" || $1 == "nz" ? "quakes" : $1), $2, $12, $13 }' "$1"; }
fields "$tmp/cross.rows" | average 'kepler eeg quakes' > "$tmp/out"
cmp "$tmp/out" - <<'END'
refined 3.0633/37.92 8.5010/27.25 11.4109/23.73
cross 2.3890/56.08 7.3511/32.22 4.9612/45.93
same 2.2777/56.27 7.2254/34.28 4.5348/46.64
native 2.2777/56.27 7.3025/34.52 5.0433/46.12
END
fields "$tmp/strides.rows" | average 'kepler eeg quakes' > "$tmp/out"
cmp "$tmp/out" - <<'END'
refined 3.0633/37.92 8.5010/27.25 11.4109/23.73
cross 2.3890/56.08 7.3511/32.22 4.9612/45.93
cross128 2.4224/56.46 7.2791/32.78 4.7831/46.34
cross256 2.3094/56.17 7.0031/33.60 3.3500/47.68
cross512 2.2990/56.39 7.0727/33.14 3.3503/47.62
cross1024 2.1796/56.39 7.0268/33.83 2.9245/46.62
cross2048 2.1796/56.39 7.0268/33.83 2.9245/46.62
same 2.2777/56.27 7.2254/34.28 4.5348/46.64
same128 2.3527/55.48 7.3198/33.82 3.9529/48.28
same256 2.2013/56.84 7.3186/33.56 3.0254/48.99
same512 2.1800/58.77 7.3535/33.46 2.8954/48.95
same1024 2.2228/55.70 7.1640/33.82 2.6090/49.14
same2048 2.2228/55.70 7.1640/33.82 2.6089/49.14
fixed16 2.7913/55.30 8.0377/31.33 7.3158/43.54
fixed32 2.6883/57.03 7.8625/31.49 6.4395/45.25
fixed64 2.1287/60.52 7.2209/34.01 4.6415/47.62
fixed128 2.3229/58.08 7.1647/33.66 3.9983/48.57
fixed256 2.1383/59.16 6.9141/35.18 3.0454/48.74
fixed512 2.2564/56.89 7.0683/32.79 2.9996/48.44
fixed1024 1.9951/57.16 7.0122/34.55 2.8649/47.01
fixed2048 2.5393/55.46 7.1496/32.81 3.3142/46.22
END

# Every row, including its training IDs and chosen schedule or region.
(cd "$tmp" && cksum transfer.rows multiscale.rows quakes.rows cross.rows strides.rows) > "$tmp/out"
cmp "$tmp/out" - <<'END'
3137481903 2148026 transfer.rows
1180740847 765690 multiscale.rows
2885182459 1563373 quakes.rows
134669020 777663 cross.rows
1968543415 3743296 strides.rows
END

reject() {
    status=0
    "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 2 ] && [ ! -s "$tmp/out" ] && grep -q '^usage: ' "$tmp/err"
}
for mode in transfer multiscale earthquakes cross_domain; do
    reject "$tmp/$mode"
    reject "$tmp/$mode" "$data" stars
    reject "$tmp/$mode" "$data" '' --strides
done
reject "$tmp/transfer" "$data" eeg extra
reject "$tmp/multiscale" "$data" parkfield
reject "$tmp/earthquakes" "$data" --strides
reject "$tmp/cross_domain" "$data" --strides max
reject "$tmp/cross_domain" "$data" --strides --strides
reject "$tmp/cross_domain" "$data" max --strides extra

malformed() {
    status=0
    "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 1 ] && [ "$(wc -l < "$tmp/out")" -le 1 ] && grep -q malformed "$tmp/err"
}
mkdir -p "$tmp/bad/astronomy/cohort" "$tmp/bad/seismology/events" "$tmp/bad/seismology/geonet"
# A second star under the first one's name would join two folds.
awk -F, 'NR == 1 { first=$1 } NR == 2 { sub(/^[^,]*/, first) } { print }' \
    "$data/astronomy/cohort/series.csv" > "$tmp/bad/astronomy/cohort/series.csv"
malformed "$tmp/transfer" "$tmp/bad" kepler
malformed "$tmp/multiscale" "$tmp/bad" kepler
malformed "$tmp/multiscale" "$tmp/bad" eeg
# A Californian event among the New Zealand ones would be in training.
cp "$data/seismology/events/series.csv" "$tmp/bad/seismology/events/"
event=$(sed -n '1s/,.*//p' "$data/seismology/events/series.csv")
sed "1,3s/^[^,]*/$event/" "$data/seismology/geonet/series.csv" > "$tmp/bad/seismology/geonet/series.csv"
malformed "$tmp/earthquakes" "$tmp/bad" max
malformed "$tmp/cross_domain" "$tmp/bad" max
echo "extrema studies match"
