#!/bin/sh
# A subset of the independent Ed25519 Dalek export_identity_inventory archive
# 13f6f1918802650593669f81d4530af9a892497f954b997ea02eb405d996ca78.
# Keep the complete declaration block and original order.
set -eu
derive=$1
coverage=archive-coverage-v205
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-octet-contract.XXXXXXXX")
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
    gzip -dc "$here/maintainer/octet-contract/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v201 archive-coverage-v203; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 16 .* open 16$' "$work/out"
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

fixture claims 16 70a4ff79ab5ffcb8c6953ded8e6aa7cbfa258f88dcf5a329cd5bf26139b3f6d4 \
    'octet_constant 1 octet_split 3 octet_join 1 octet_positions 2 octet_roundtrip 1 octet_guard 2 octet_width 3 octet_refusal 1 octet_shape 2' \
    's/ed25519_dalek::/context::/g;s/ed25519::/pair::/g;s/m_ed25519/m_pair/g;s/m_edwards/m_point/g;s/m_sha512/m_digest/g;s/T_Signature/T_Parts/g;s/T_Hasher/T_Storage/g;s/T_Algorithm/T_Method/g;s/sf_field_prime/sf_positive/g;s/sf_canonical_encoding/sf_supported/g;s/sf_initial/sf_begin/g;s/sf_width/sf_extent/g;s/sf_appended/sf_pushed/g;s/x0_nonce/x0_first/g;s/x0_key/x0_left/g;s/x0_message/x0_input/g;s/x0_signature/x0_both/g;s/x0_bytes/x0_octets/g;s/x0_ctx/x0_session/g;s/x0_algorithm/x0_mode/g;s/b0_i/b0_idx/g;s/b0_sig/b0_pair/g;s/b1_i/b1_idx/g;s/b1_j/b1_cursor/g'

# A nonzero decimal and byte lists of the same lengths still fit.
# These changes are independent of the fixed record field names.
sed '177s/([0-9][0-9]* : Int)/(100000000000000000000001 : Int)/' "$work/defs" > "$work/alternate"
printf '\000' >> "$work/alternate"
i=1
while [ "$i" -lt 15 ]; do
    pack "$i" "$work/$i" >> "$work/alternate"
    i=$((i+1))
done
sed 's/(128 : Int)/(37 : Int)/g' "$work/15" > "$work/different"
pack 15 "$work/different" >> "$work/alternate"
pack 16 "$work/16" >> "$work/alternate"
if cmp -s "$work/claims" "$work/alternate"; then exit 1; fi
positive "$work/alternate"

# Change each conclusion without changing the record identifier.
mutate 1 '$s/≠/=/'
mutate 2 '$s/(32 : Int) +/(31 : Int) +/'
mutate 3 '$s/(64 : Int)/(63 : Int)/'
mutate 4 '$s/\.f_s/.f_r/'
mutate 5 '$s/\.f_r/.f_s/'
mutate 6 '$s/(128 : Int)/(127 : Int)/'
mutate 7 '$s/(255 : Int)/(254 : Int)/'
mutate 8 '$s/ = / ≠ /'
mutate 9 '$s/(16 : Int)/(15 : Int)/'
mutate 10 '$s/x0_hashed = true/x0_hashed = false/'
mutate 11 '$s/x0_final_hash = true/x0_final_hash = false/'
mutate 12 '$s/(63 : Int)/(62 : Int)/'
mutate 13 '$s/= true/= false/'
mutate 14 '$s/¬//'
mutate 15 '$s/(128 : Int)/(256 : Int)/g'
mutate 16 '$s/= (32 : Int)/= (31 : Int)/'
reject_changes

# Change supporting hypotheses and retain original conclusions.
printf '%s\000' "$(cat "$work/defs")" > "$work/changed"
mutate 2 '4s/(32 : Int) +/(31 : Int) +/'
mutate 3 '6s/false/true/'
mutate 4 '23s/(32 : Int)/(31 : Int)/'
mutate 5 '18s/x1_s/x1_r/'
mutate 6 '12s/(128 : Int)/(129 : Int)/'
mutate 7 '17s/(3 : Int)/(4 : Int)/'
mutate 8 '27s/x0_parsed\.f_s/x0_parsed.f_r/'
mutate 9 '10s/(16 : Int)/(17 : Int)/'
mutate 10 '27s/v_Sha512/v_Sha384/'
mutate 11 '65s/v_Sha512/v_Sha384/'
mutate 12 '29s/x0_key/x0_message/'
mutate 13 '3s/(64 : Nat)/(63 : Nat)/'
mutate 14 '4s/(255 : Int)/(15 : Int)/'
total=13
reject_changes

# A non-canonical literal, duplicate declaration or different
# record and width equations must not supply the old proof.
change_definition 1 '177s/([0-9][0-9]* : Int)/(0 : Int)/'
change_definition 1 '177s/([0-9][0-9]* : Int)/(00 : Int)/'
change_definition 1 '176,177p'
change_definition 3 '9s/f_s/f_r/'
change_definition 4 '8s/List Int/Int/'
change_definition 8 '9p'
change_definition 8 '7,10p'
change_definition 10 '130s/(64 : Int)/(63 : Int)/'
change_definition 10 '136s/v_Sha512/v_Sha384/'
change_definition 10 '144s/x0_ctx.f_algorithm/MakotoPkg.m_sha512.T_Algorithm.v_Sha384/'
change_definition 11 '147s/sf_appended_prefix/sf_other/'
change_definition 11 '143,144p'
change_definition 11 '37s/f_algorithm/f_alternate/'
change_definition 13 '32s/v_Sha384/v_Sha512/'
change_definition 13 '130s/(64 : Int)/(65 : Int)/'
change_definition 15 '9s/f_s/f_other/'

echo "Octet positions, pair assembly, array shapes and output widths checked with $coverage."
