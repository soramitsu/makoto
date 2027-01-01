#!/bin/sh
# Check one emitted reconciliation library against the independent references.
# usage: test.sh KERNEL.c [CAPTURE]
# KERNEL.c is the output of makotoc emit-c --library --release.
# CAPTURE is the output of `capture_rows stream`. It adds the caller capture.
# Every expected digest comes from an archived result or an independent model.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
[ "$#" -ge 1 ] && [ "$#" -le 2 ] && [ -f "$1" ] || { sed -n '3s/^# //p' "$0" >&2; exit 2; }
kernel=$1
capture=${2:-}
work=$(mktemp -d "${TMPDIR:-/tmp}/reconciliation-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "failed: $1" >&2; exit 1; }
hash() { if command -v sha256sum >/dev/null; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
pin() {
    got=$(hash < "$2")
    [ "$got" = "$1" ] || fail "$3: expected $1, got $got"
    echo "same $3"
}
line() { [ "$2" = "$1" ] || fail "$3: expected '$1', got '$2'"; echo "same $3"; }
# usage: schedule TRIALS COLUMN 'ORDERS' ROWS NAME
# The trial number and its arm order start at COLUMN. Each block of trials
# uses every order, in the sequence that the timing readers expect.
schedule() {
    awk -F, -v at="$2" -v want="$3" -v rows="$4" '
        BEGIN { n = split(want, order, " ") }
        NR == 1 { next }
        { k = (NR - 2) % n + 1; if ($(at) != k || $(at + 1) != order[k]) { bad = 1; exit } }
        END { exit bad || NR != rows + 1 }' "$1" || fail "$5"
    echo "same $5"
}

sh "$here/kernel.sh" "$kernel" "$work/kernel.o"
sh "$here/build.sh" "$work/measure" "$work/kernel.o"
run=$work/measure

# The archived transcript says "the Rust port" where the receipt rules now
# stand. The ten lines keep the digest of the original preflight.
"$run" check > "$work/check"
sed -e 's/the receipt rules left their totals partly updated (kernel: never)/the Rust port left its totals partly updated (Makoto: never)/' \
    -e 's/report_period and the receipt rules but/report_period and Rust but/' -e 10q "$work/check" > "$work/preflight"
pin d00755966600da97607167c42ab2f991fc0032acaf1ac1c2e61c88d20ce2fa7a "$work/preflight" 'ten preflight lines'
line 'later reference vectors: 4 checks, 0 mismatches' "$(sed -n 11p "$work/check")" 'later vectors'
line 'record_batch 1000000 rows (199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050)' \
    "$("$run" million)" 'million rows'

for reference in matched headroom local difference delta valid-first; do
    line '9437184 validation decisions against the original rule' "$("$run" decisions "$reference")" "$reference decisions"
done
for reference in headroom local difference delta; do
    line '4674 batches, 3742517 accepted rows, outcomes 0..6 [3431, 28, 28, 28, 544, 587, 28]' \
        "$("$run" capacity "$reference")" "$reference capacity"
done
for reference in delta valid-first; do
    line '1960 batches, 8347920 accepted rows, outcomes 0..6 [680, 640, 164, 156, 0, 0, 320]' \
        "$("$run" selector "$reference")" "$reference selector"
done

# delta_checks.expected() derives the same rows from closed forms.
"$run" publication original > "$work/publication"
pin 4b56b60292239c7757d378044167cb7d1d10168004d3f2b107ba16e1426b3a88 "$work/publication" 'publication snapshots'
"$run" holdouts difference > "$work/holdouts"
pin 388cd4395b657638253688c91ef45a26c3565598413727008cdad01bab92ad8a "$work/holdouts" 'holdout snapshots'
"$run" mixes 4 original "$work/mixes" "$work/mix-trials" > /dev/null
pin bd07607de7d2ccf4126ebf6907dbf460f6618b6a9be586857136ed048f49d84b "$work/mixes" 'mix prefixes'
schedule "$work/mix-trials" 2 'MR RM RM MR' 28 'mix schedule'
"$run" seeds 4 original "$work/seeds" "$work/seed-trials" > /dev/null
pin af25e452034b735d61a353eaf3a868a2ef50ab8d261ca732a7cd62c8eb271900 "$work/seeds" 'seed prefixes'
schedule "$work/seed-trials" 3 'MR RM RM MR' 60 'seed schedule'
"$run" chain 6 original "$work/chain-trials" > "$work/chain"
grep -Fq 'all seven totals agree: (199782, 83800600, 79651843, 4148757, 800218, 1599865, 10690050)' "$work/chain" ||
    fail 'chain totals'
echo 'same chain totals'
schedule "$work/chain-trials" 1 'MCR CRM RMC MRC RCM CMR' 6 'chain schedule'

# The archived Rust caller also counted 160,000,000 bytes of its receipt
# records. This caller keeps the same eight columns and reads one row at a time.
line '52428800 column bytes [27, 56, 72, 80, 6, 15, 0, 6]' "$("$run" projection headroom)" 'bounded caller cases'
"$run" columns > "$work/columns"
pin 54b736583206f14b9c2e3c86842edf865e9285f6b73a89bb95e4ad7a546d41a6 "$work/columns" 'bounded caller columns'
line '5 3 8 5' "$("$run" fault)" 'bounded caller refusal'

# Controls. Each must fail, or return its own wrong result.
# The boundary sets alone must expose the altered oracle.
sh "$here/build.sh" --control "$work/control" "$work/kernel.o" -O1
if "$work/control" check 0 0 > "$work/broken"; then fail 'accepted the oracle with known errors'; fi
line 'total 6664493 checks, 8208 mismatches' "$(grep '^total ' "$work/broken")" 'oracle control'
if "$work/control" mixes 4 original "$work/broken-mixes" "$work/broken-trials" > /dev/null 2>&1; then
    fail 'accepted wrong retail totals'
fi
echo 'rejected wrong retail totals'
while read -r name want; do
    sh "$here/build.sh" --caller "$name" "$work/$name" "$work/kernel.o" -O0
    line "$want" "$("$work/$name" fault)" "caller control $name"
done <<'CASES'
local_index 1 3 8 5
credited_refusal 6 3 8 5
lost_code 5 0 8 5
stale_column 4 7 8 4
later_read 5 3 9 5
reversed 6 3 8 6
CASES

if [ "$(uname -m)" != arm64 ] && [ "$(uname -m)" != aarch64 ]; then
    echo 'skipped the ARM64 observers on this host'
    exit
fi
sh "$here/build.sh" --observe "$work/observe" "$work/kernel.o" -O1
observe=$work/observe
while read -r name input output; do
    "$observe" requests "$name" > "$work/$name.in"
    pin "$input" "$work/$name.in" "$name requests"
    "$observe" "$name" "$work/$name.in" > "$work/$name.out"
    pin "$output" "$work/$name.out" "$name observations"
done <<'PINS'
allocations 586f5ac6b685befb0a3b2f986f507175fa540d2682463290ce8aa08205c82487 b6739b105a74bba725dd596da6a6f4c8495dd0a936ac486f7e1c28c9db66a5fb
releases 862d1de8643cebe025135400469244c5c38cf97a62bc8b488e2b6a82baf12116 54374fa377c0eaa0f4290c5abe734c88943e7967da7513295c1ba29f18fe1523
calls 8e5eee5dac56b25f6bfa6461dc53a5566d212df48b282058c8a3cc7955fe0942 8bc47e98256c97971efdbb88b8d9a8d5d7a3d2fd56c22962c1ae8cb46186c45e
PINS
for name in allocations releases calls; do
    printf 'x\n' > "$work/bad"
    if "$observe" "$name" "$work/bad" > /dev/null 2>&1; then fail "accepted malformed $name"; fi
    { cat "$work/$name.in"; head -n 1 "$work/$name.in"; } > "$work/bad"
    if "$observe" "$name" "$work/bad" 2> /dev/null | cmp -s - "$work/$name.out"; then fail "ignored an extra $name request"; fi
    # Without the observer the same mode must stop.
    if "$run" "$name" "$work/$name.in" > /dev/null 2>&1; then fail "$name ran without its observer"; fi
done
echo 'rejected malformed, extra and unobserved requests'

if [ -n "$capture" ]; then
    "$run" capture "$capture"
    # Change the last digit of the trace.
    size=$(($(wc -c < "$capture") - 40))
    { head -c "$size" "$capture"; printf 9; tail -c +$((size + 2)) "$capture"; } > "$work/changed"
    if cmp -s "$capture" "$work/changed"; then
        { head -c "$size" "$capture"; printf 8; tail -c +$((size + 2)) "$capture"; } > "$work/changed"
    fi
    if "$run" capture "$work/changed" > /dev/null 2>&1; then fail 'accepted a changed capture'; fi
    echo 'rejected a changed capture'
fi
echo 'All reconciliation driver checks passed.'
