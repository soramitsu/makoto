#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_sccp archive ffc0bd775d3ece1ca080f093a661475ca8987fd24d23d7de0f0753ecbc403175.
set -eu
derive=$1
coverage=archive-coverage-v213
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-digest-vectors.XXXXXXXX")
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
    gzip -dc "$here/maintainer/digest-vectors/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v209 archive-coverage-v211; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 14 .* open 14$' "$work/out"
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

fixture claims 14 29cba80e312e779191b1818fed18ed6e23e81e9550c0468d8db200b9fd2c5527 \
    'vector_single 13 vector_bundle 1' \
    's/light_client_profile/fixture/g;s/m_keccak/m_transform/g;s/m_sha3/m_state/g;s/sf_is_keccak256/sf_valid/g;s/sf_permuted/sf_steps/g;s/x0_s/x0_input/g;s/x0_word/x0_bits/g;s/T_Ethereum/T_Input/g'

# Mutate a digest byte, reverse a negation or change a record value.
mutate 1 's/(231 : Int)/(230 : Int)/'
mutate 2 's/18446744073709551615/18446744073709551614/'
mutate 3 's/^¬//'
mutate 4 's/(56 : Int)/(57 : Int)/'
mutate 5 's/4886718345/4886718346/'
mutate 6 's/^¬//'
mutate 7 's/false/true/'
mutate 8 's/true/false/'
mutate 9 's/3600000/3600001/'
mutate 10 's/^¬//'
mutate 11 's/f_version := (1/f_version := (2/'
mutate 12 's/2864434397/1/g'
mutate 13 's/^¬//'
mutate 14 's/1606824023/1606824024/'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"

# Check the exact application spine, word ranges and both lengths.
mutate 1 's/255 : Int)$/254 : Int)/'
mutate 2 's/18446744073709551615/18446744073709551616/'
mutate 3 's/sf_ethereum_message/sf_ton_message/'
mutate 4 's/(86 : Int)/(87 : Int)/'
mutate 5 's/(86 : Int)/(85 : Int)/g'
mutate 6 's/(86 : Int)/(85 : Int)/'
mutate 7 's/f_testnet := false/f_testnet := undefined/'
mutate 8 's/(130 : Int)/(86 : Int)/g'
mutate 9 's/f_freshness_margin_ms/f_missing/'
mutate 10 's/157 : Int/256 : Int/'
mutate 11 's/f_version := (1/f_version := (4294967296/'
mutate 12 's/(170 : Int)/(169 : Int)/'
mutate 13 's/replicate (32/replicate (31/'
mutate 14 's/\.f_profile_hash/.f_missing/'
reject_changes

# Every equation consulted by replay is checked on a fresh input.
change_definition 1 '78s/Makoto.bor/Makoto.band/'
change_definition 1 '81s/(20 : Int)/(19 : Int)/'
change_definition 1 '86s/(62 : Int)/(61 : Int)/'
change_definition 1 '91s/b3_i b5_lane/b3_i b3_i/'
change_definition 1 '96s/(24 : Int)/(23 : Int)/'
change_definition 1 '99s/32898/32897/'
change_definition 1 '119s/x0_pos %/x0_byte %/'
change_definition 1 '122s/x0_start + x0_n/x0_start - x0_n/'
change_definition 1 '127s/(256 : Int)/(255 : Int)/'
change_definition 1 '130s/(255 : Int)/(254 : Int)/'
change_definition 1 '133s/(342 : Int)/(341 : Int)/'
change_definition 4 '136s/(54 : Int)/(53 : Int)/'
change_definition 7 '139s/4294967293/4294967292/'
change_definition 11 '142s/x0_at -/x0_at +/'
change_definition 11 '145s/f_ton_testnet/f_ton/'
change_definition 1 '148s/(256 : Int)/(255 : Int)/'
change_definition 4 '153s/(86 : Int)/(84 : Int)/'
change_definition 7 '158s/(130 : Int)/(129 : Int)/'
change_definition 11 '163s/(170 : Int)/(171 : Int)/'
change_definition 1 '168s/replicate (32/replicate (31/'
change_definition 1 '173s/135/134/'
change_definition 1 '176s/136/135/'
echo 'Recomputed 14 digest claims and their renamings. Refused 28 changed inputs and 22 changed equations.'
