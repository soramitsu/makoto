#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_sccp archive ffc0bd775d3ece1ca080f093a661475ca8987fd24d23d7de0f0753ecbc403175.
set -eu
derive=$1
coverage=archive-coverage-v209
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-stream-fold.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

check() {
    expected=$1
    shift
    code=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != "$expected" ]; then
        echo "Expected $expected, got $code for $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
    if [ "$expected" = 1 ]; then test ! -s "$work/out"; fi
}

digest() {
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$1")
    else hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}

positive() {
    check 0 "$coverage" "$1" "$(digest "$1")"
    grep -q "^total $total .* open 0$" "$work/out"
    grep -q " $labels " "$work/out"
}

pack() {
    printf '%s\000%s\000' "$(cat "$work/key$1")" "$(cat "$2")"
}

fixture() {
    total=$2
    pin=$3
    labels=$4
    gzip -dc "$here/maintainer/stream-fold/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v205 archive-coverage-v207; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 7 .* open 7$' "$work/out"
    done
    positive "$work/claims"
    tr '\000' '\037' < "$work/claims" | sed "$5" | tr '\037' '\000' > "$work/renamed"
    if cmp -s "$work/claims" "$work/renamed"; then exit 1; fi
    positive "$work/renamed"

    # The selected records contain no unit separator. Reconstruct
    # the exact original bytes before changing any individual field.
    tr '\000' '\037' < "$work/claims" | awk -v dir="$work" '
        BEGIN { RS = "\037" }
        NR == 1 { printf "%s", $0 > (dir "/defs"); next }
        NR % 2 == 0 { key = $0; next }
        {
            n = int(NR / 2)
            printf "%s", $0 > (dir "/" n)
            printf "%s", key > (dir "/key" n)
        }
    '
    cat "$work/defs" > "$work/packed"
    printf '\000' >> "$work/packed"
    cp "$work/packed" "$work/changed"
    i=1
    while [ "$i" -le "$total" ]; do
        pack "$i" "$work/$i" >> "$work/packed"
        i=$((i+1))
    done
    cmp "$work/packed" "$work/claims"
}

mutate() {
    sed "$2" "$work/$1" > "$work/edit"
    if [ "$(cat "$work/edit")" = "$(cat "$work/$1")" ]; then exit 1; fi
    pack "$1" "$work/edit" >> "$work/changed"
}

reject_changes() {
    check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total $total .* open $total$" "$work/out"
    check 1 "$coverage" "$work/changed" "$pin"
}

change_definition() {
    sed "$2" "$work/defs" > "$work/edit"
    if cmp -s "$work/edit" "$work/defs"; then exit 1; fi
    printf '\000' >> "$work/edit"
    pack "$1" "$work/$1" >> "$work/edit"
    check 3 "$coverage" "$work/edit" "$(digest "$work/edit")"
    grep -q '^total 1 .* open 1$' "$work/out"
}

fixture claims 7 c3603dc0957dce6c5aaa692a894245f9f3ac5ddd815dd5b7218ac4e049e87721 \
    'stream_fold_start 1 stream_fold_step 1 stream_write_start 1 stream_write_step 1 stream_write_exit 1 stream_first_block 1 stream_second_block 1' \
    's/light_client_profile/sample/g;s/x0_lanes/x0_words/g;s/x0_message/x0_packet/g;s/x0_start/x0_first/g;s/t0_0/t90_0/g;s/cw6_0/cw80_0/g;s/sf_encoded/sf_output/g;s/sha3/parts/g'

# Change the goal while leaving every guard and application in place.
mutate 1 '$s/x0_i - x0_start/x0_i - x0_end/'
mutate 2 '$s/x2_lanes/x1_lanes/'
mutate 3 '$s/x3_lanes x0_i/x3_lanes (1 : Int)/'
mutate 4 '$s/x2_out/x1_out/'
mutate 5 '$s/x0_state/x3_lanes/'
mutate 6 '$s/t1_0/x1_lanes/'
mutate 7 '$s/x0_len/t2_0/'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"

# Exercise each essential guard, write position and branch polarity.
mutate 1 '/(h6 : /s/x0_start/x0_end/'
mutate 2 '/(h12 : /s/x0_end/(256 : Int)/'
mutate 3 '/(h20 : /s/(0 : Int)/(1 : Int)/'
mutate 4 '/(h47 : /s/t1_0/x0_i/'
mutate 5 '/(h26 : /s/false/true/'
mutate 6 '/(h7 : /s/true/false/'
mutate 7 '/(h6 : /s/136/1/'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/(h2 : /s/255/254/g'
mutate 2 '/(h23 : /s/t1_0/x1_i/'
mutate 3 '/(h18 : /s/replicate (32/replicate (31/'
mutate 4 '/(h37 : /s/(8 : Int)/(7 : Int)/'
mutate 5 '/(h12 : /s/135/134/'
mutate 6 '/(h10 : /s/(0 : Int)/(1 : Int)/'
mutate 7 '/(h18 : /s/136/135/'
reject_changes

# Keep every statement intact and alter a single equation used by it.
change_definition 1 '122s/then x0_lanes/then x0_data/'
change_definition 2 '119s/x0_pos %/x0_byte %/'
change_definition 2 '122s/x0_start + x0_n/x0_start - x0_n/'
change_definition 3 '168s/replicate (32/replicate (31/'
change_definition 4 '127s/(256 : Int)/(255 : Int)/'
change_definition 4 '168s/x0_n - (1/x0_n - (2/'
change_definition 5 '173s/135/134/'
change_definition 6 '176s/136/135/'
change_definition 7 '176s/24 : Int/23 : Int/'
echo 'Seven stream equations replayed with renaming and thirty changes rejected.'
