#!/bin/sh
# Selected statements and original declarations from the independent
# AES archive f699b816525d5f89c32a209b5f1fbac8e590dab979080cceac1a564d9972d927.
set -eu
derive=$1
coverage=archive-coverage-v193
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-window-contract.XXXXXXXX")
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
    grep -q ' window_selected 5 window_unchanged 1 window_boundaries 2 window_literals 2 ' "$work/out"
}

pack() {
    printf '%s\000%s\000' "$(cat "$work/key$1")" "$(cat "$2")"
}

fixture() {
    total=$2
    pin=$3
    labels=$4
    gzip -dc "$here/maintainer/window-contract/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v187 archive-coverage-v191; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 19 .* open 19$' "$work/out"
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

fixture claims 19 969568392164d6388fa0713f920b52bfb5d5d045e7daa89a86a6cd3455714dd0 \
    'window_schedule 1 window_frame 4 window_shift 2 window_stride 2' \
    's/aes_block::/changed::/g;s/m_aes_block/m_window/g;s/T_Schedule/T_Layout/g;s/f_rounds/f_count/g;s/f_keys/f_data/g;s/sf_valid_schedule/sf_accept/g;s/sf_valid_key_len/sf_allowed/g;s/sf_rounds_of/sf_count/g;s/sf_window/sf_fits/g;s/x0_key/x0_material/g;s/x0_data/x0_input_data/g;s/x0_rounds/x0_count/g;s/x0_lane/x0_column/g;s/x1_lane/x1_column/g;s/x0_at/x0_position/g;s/b0_k/b0_before/g;s/b1_k/b1_after/g;s/b0_s/b0_state/g'

# Check each conclusion with its original ID and recomputed pin.
# The none branch has contradictory hypotheses, so the replacement
# there also checks rejection of an unsupported conclusion.
mutate 1 '$s/(4 : Int)/(8 : Int)/'
mutate 2 '$s/get x0_data b0_k/get x0_data (b0_k + (1 : Int))/'
mutate 3 '$s/16 : Int/15 : Int/'
mutate 4 '$s/get x0_data b0_k/get x0_data (b0_k + (1 : Int))/'
mutate 5 '$s/16 : Int/15 : Int/'
mutate 6 '$s/65535/32767/'
mutate 7 '$s/255/127/'
mutate 8 '$s/18446744073709551615/15/'
mutate 9 '$s/18446744073709551615/15/'
mutate 10 '$s/False/(0 : Int) = (1 : Int)/'
mutate 11 '$s/sf_valid_schedule x0_keys/sf_valid_key_len (0 : Int)/'
mutate 12 '$s/sf_valid_schedule x0_keys/sf_valid_key_len (0 : Int)/'
mutate 13 '$s/x0_late = true/x0_late = false/'
mutate 14 '$s/sf_valid_schedule x0_keys/sf_valid_key_len (0 : Int)/'
mutate 15 '$s/(5 : Int)/(6 : Int)/'
mutate 16 '$s/sf_valid_schedule x0_keys/sf_valid_key_len (0 : Int)/'
mutate 17 '$s/(5 : Int)/(6 : Int)/'
mutate 18 's/= (240 : Int)/= (239 : Int)/'
mutate 19 's/= (240 : Int)/= (239 : Int)/'
reject_changes

# Change guarded operands, shift and index limits, returned aliases,
# and the boundaries of universal guarantees. Reflexivity needs no
# assumptions, so for those two claims compare distinct reads again.
# The final two controls change literal byte values in closed claims.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '27s/14 : Int/13 : Int/'
mutate 2 '$s/get x0_data b0_k/get x0_data (0 : Int)/'
mutate 3 '30s/16 : Int/17 : Int/'
mutate 4 '$s/get x0_data b0_k/get x0_data (0 : Int)/'
mutate 5 '30s/16 : Int/17 : Int/'
mutate 6 '9s/16 : Int/17 : Int/'
mutate 7 '72s/8 : Int/9 : Int/'
mutate 8 '4s/x0_round ≤/x0_round ≥/'
mutate 9 '4s/x0_round ≤/x0_round ≥/'
mutate 10 '2s/32 : Nat/15 : Nat/'
mutate 11 '12s/x0_keys = t1_0/x0_keys = x0_keys/'
mutate 12 '12s/x0_keys = t1_0/x0_keys = x0_keys/'
mutate 13 '20s/5 : Int/4 : Int/'
mutate 14 '12s/x0_keys = t1_0/x0_keys = x0_keys/'
mutate 15 '39s/b1_k < (4 : Int)/b1_k < (3 : Int)/'
mutate 16 '12s/x0_keys = t1_0/x0_keys = x0_keys/'
mutate 17 '48s/b1_k < (4 : Int)/b1_k < (3 : Int)/'
mutate 18 's/\[(0 : Int), (1 : Int)/[(256 : Int), (1 : Int)/g'
mutate 19 's/(15 : Nat) (0 : Int)/(15 : Nat) (256 : Int)/g'
reject_changes

# Keep the complete formula while altering a declaration it uses.
change_definition 1 '8s/f_rounds/f_other/'
change_definition 1 '15s/14 : Int/13 : Int/'
change_definition 1 '18s/32 : Int/33 : Int/'
change_definition 1 '21s/x0_s.f_rounds/(10 : Int)/'
change_definition 1 '17,19p'
change_definition 8 '15s/14 : Int/18446744073709551615 : Int/'
change_definition 9 '15s/14 : Int/18446744073709551615 : Int/'
change_definition 10 '18s/32 : Int/33 : Int/'
change_definition 11 '14,16p'
change_definition 12 '20s/T_Schedule/T_Other/'
change_definition 13 '24s/16 : Int/15 : Int/'
change_definition 14 '14s/sf_valid_schedule/sf_other/'
change_definition 15 '24s/16 : Int/17 : Int/'
change_definition 16 '9s/f_keys/f_other/'
change_definition 17 '24s/16 : Int/17 : Int/'
change_definition 18 '9s/List Int/Int/'
change_definition 19 '8s/Int/Bool/'

echo "Window guards, unchanged bytes, bounds and record refinements checked with $coverage."
