#!/bin/sh
# The default archive checks need no COCO installation.
set -eu
case "$#:${1:-}" in 0:|1:--live) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/target-time-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/timing/build.sh" "$tmp"
driver=$tmp/target/debug/target_time
reject() {
    if "$@" > "$tmp/output" 2> "$tmp/error"; then
        echo "unexpected success for $*" >&2
        exit 1
    fi
}
reject sh "$here/target_time.sh" --study plateau --previous stalls --current turns --out "$tmp/wrong.csv"
grep -q '^unexpected solver pair' "$tmp/error"
[ ! -e "$tmp/wrong.csv" ]
ln -s wrong.csv "$tmp/dangling"
reject sh "$here/target_time.sh" --study plateau --previous stalls --out "$tmp/dangling"
grep -q '^refusing to overwrite' "$tmp/error"
[ ! -e "$tmp/wrong.csv" ]
if [ "${1:-}" = --live ]; then
    seed=${MAKOTO_SEED:-$here/../../../target/toolchain/makoto-seed}
    . "$here/coco/build.sh"
    coco_compile "$here" "$tmp"
    previous=stalls
    sh "$here/coco/solver.sh" "$seed" "$tmp/$previous.so" "$previous"
fi

# Check warmup and two measured pairs for every case. Compare the entire
# Q48 integer as a string to avoid losing its low bits in awk.
for study in plateau turns recall rebound rescue sweep twins ninth fourlate crossing \
             reconsider range14 horizon5 trough7 bend8 ridge6; do
    for d in 320 640; do
        file=$here/$study/replay$d.csv.gz
        : > "$tmp/$d"
        if [ -f "$file" ]; then gzip -cd < "$file" > "$tmp/$d"; fi
    done
    archive=target budget=1024
    # target.csv.gz for ridge6 restarts alternation halfway through.
    # Its 640-call archive is a single run in study order.
    if [ "$study" = ridge6 ]; then archive=target640 budget=640; fi
    "$driver" 0 "$study" 0 "$budget" 2 "$tmp/320" "$tmp/640" > "$tmp/plan"
    gzip -cd < "$here/$study/$archive.csv.gz" > "$tmp/target.csv"
    awk -F, -v cap="$budget" '$3==1 || $3==2 {
        first = ($4=="current")
        if ($3==1) {
            print $1,16,$2,cap,$5,1-first
            print $1,16,$2,cap,$5,first
        }
        print $1,16,$2,cap,$5,first
        print $1,16,$2,cap,$5,1-first
    }' "$tmp/target.csv" > "$tmp/expected"
    cmp "$tmp/expected" "$tmp/plan"
    if [ "${1:-}" = --live ]; then
        sh "$here/coco/solver.sh" "$seed" "$tmp/$study.so" "$study"
        "$tmp/coco-record" target "$tmp/$previous.so" "$tmp/$study.so" < "$tmp/plan" > "$tmp/raw"
        "$driver" 1 "$study" 0 "$budget" 2 "$tmp/320" "$tmp/640" < "$tmp/raw" > "$tmp/live"
        # Compare the case, order, ceiling and both signed stop counts.
        awk -F, 'NR==1 || $3==1 || $3==2' "$tmp/target.csv" | cut -d, -f1-7 > "$tmp/stops"
        cut -d, -f1-7 "$tmp/live" | cmp - "$tmp/stops"
        echo "matched $previous and $study signed stops"
        previous=$study
    fi
    cat "$tmp/plan" >> "$tmp/all"
done
[ "$(wc -l < "$tmp/all")" -eq 588 ]
reject "$driver" 0 ridge6 0 1025 2 "$tmp/320" "$tmp/640"
reject "$driver" 0 ridge6 0 1024 3 "$tmp/320" "$tmp/640"
reject "$driver" 0 ridge6 1 1024 2 "$tmp/320" "$tmp/640"
echo "matched Q48 ceilings and pair order for 98 cases in 16 archived studies"

# Exercise verification on two evaluations, with f0=2 and fopt=0. The
# previous solver exhausts the budget, the newer one hits on the last call.
awk -F, -v OFS=, 'NR==1 {print} $3==20776 && $24==1 {
    $8=2; $9=0; $17=($23=="current" ? "2" : ""); print
}' "$tmp/640" > "$tmp/ref"
zero='\0\0\0\0\0\0\0\0'
one='\1\0\0\0\0\0\0\0'
two='\2\0\0\0\0\0\0\0'
miss='\376\377\377\377\377\377\377\377'
elapsed='\350\3\0\0\0\0\0\0'
initial='\0\0\0\0\0\0\0\100'
common=$two$two$elapsed$zero$initial$one
old=$miss$zero$common$initial$two
new=$two$one$common$zero$two
set -- 1 ridge6 20776 2 2 "$tmp/320" "$tmp/ref"
printf '%b' "$new$old$old$new$new$old" > "$tmp/packets"
"$driver" "$@" < "$tmp/packets" > "$tmp/measured"
cat > "$tmp/expected" <<'CSV'
d,instance,repeat,first,ceiling,previous_calls,current_calls,previous_us,current_us
640,20776,1,previous,288511851128422400,-2,2,1,1
640,20776,2,current,288511851128422400,-2,2,1,1
CSV
cmp "$tmp/expected" "$tmp/measured"
for packet in "$old" "$miss$one$common$zero$two" "$two$one$common$initial$two" "$new$old"; do
    printf '%b' "$packet$old$old$new$new$old" > "$tmp/bad"
    if "$driver" "$@" < "$tmp/bad" > /dev/null 2>&1; then
        echo "invalid measurement stream accepted" >&2
        exit 1
    fi
done
echo "checked signed stops, first hits, side order and trailing data"

# All original stopping reports, including the additional budgets, repeats
# and focused retimings. Hash the complete text in the order below.
while read -r study tag selected budget pairs; do
    for d in 320 640; do
        file=$here/$study/replay$d.csv.gz
        : > "$tmp/$d"
        if [ -f "$file" ]; then gzip -cd < "$file" > "$tmp/$d"; fi
    done
    gzip -cd < "$here/$study/$tag.csv.gz" > "$tmp/trials"
    "$driver" 2 "$study" "$selected" "$budget" "$pairs" "$tmp/320" "$tmp/640" "$tmp/trials" >> "$tmp/reports"
done <<'STUDIES'
plateau target 0 1024 16
turns target-repeat 0 1024 16
turns target 0 1024 16
recall target-repeat 0 1024 16
recall target 0 1024 16
rebound target-repeat 0 1024 16
rebound target 0 1024 16
rescue target-repeat 0 1024 16
rescue target 0 1024 16
sweep target-check 1969 1024 64
sweep target-repeat 0 1024 16
sweep target 0 1024 16
twins target-repeat 0 1024 16
twins target 0 1024 16
ninth target-repeat 0 1024 32
ninth target 0 1024 32
fourlate target-repeat 0 1024 16
fourlate target 0 1024 16
crossing target-repeat 0 1024 16
crossing target 0 1024 16
range14 target 0 1024 16
horizon5 target 0 1024 24
trough7 target 0 1024 24
bend8 target 0 1024 24
ridge6 target 0 1024 24
ridge6 target640 0 640 12
ridge6 target768 0 768 12
ridge6 target896 0 896 12
reconsider focus2622 2622 1024 24
reconsider focus2631 2631 1024 24
reconsider target-repeat 0 1024 12
reconsider target 0 1024 12
STUDIES
hash=$(shasum -a 256 "$tmp/reports")
[ "${hash%% *}" = 5308c607b32be15de9d58af1df0c2bb0e83e74ec85df7bf1fe1eefa4f32551d3 ]
echo "matched all 32 stopping reports byte for byte"

for column in 3 4 5 6 7 8 9; do
    awk -F, -v OFS=, -v c="$column" 'NR==2 {$c=0} {print}' "$tmp/trials" > "$tmp/bad"
    if "$driver" 2 reconsider 0 1024 12 "$tmp/320" "$tmp/640" "$tmp/bad" > /dev/null 2>&1; then
        echo "accepted corrupted column $column" >&2
        exit 1
    fi
done
echo "rejected seven invalid timing archives"
