#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v265
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-packet.XXXXXXXX")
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
    gzip -dc "$here/maintainer/packet/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v261 archive-coverage-v263; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 12 .* open 12$' "$work/out"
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

fixture claims 12 f99057010b4a60c3b604eb5c302c13d5f24f7288add671b78464c76cded32b74 \
    'packet_assertion 11 packet_example 1' \
    's/httparse/scanner/g;s/T_Response/T_Message/g;s/sf_/sf_spec_/g;s/x0_data/x0_bytes/g;s/x0_packet/x0_message/g;s/b0_h/b0_item/g;s/cr2/cr52/g'

# A different reason phrase does not change the framing. The
# literal is repeated in several calls in the closed example.
tr '\000' '\037' < "$work/claims" | sed 's/(79 : Int), (75 : Int), (13 : Int)/(79 : Int), (107 : Int), (13 : Int)/g' | tr '\037' '\000' > "$work/alternate"
if cmp -s "$work/claims" "$work/alternate"; then exit 1; fi
positive "$work/alternate"
# These two assertions end in False on an unreachable parser arm.
# Negating False is a tautology, even without a parser proof.
cat "$work/defs" > "$work/tautologies"
printf '\000' >> "$work/tautologies"
for i in 1 7; do
    grep -q '^  False$' "$work/$i"
    sed '$s/False/¬(False)/' "$work/$i" > "$work/tautology"
    pack "$i" "$work/tautology" >> "$work/tautologies"
done
for mode in archive-coverage-v263 "$coverage"; do
    check 0 "$mode" "$work/tautologies" "$(digest "$work/tautologies")"
    grep -q '^total 2 .* projection 2 .* open 0$' "$work/out"
done

i=1
while [ "$i" -lt 12 ]; do
    case "$i" in
        1|7) mutate "$i" '/h14 :/s/false/true/' ;;
        *) mutate "$i" '$s/^  /  ¬(/;$s/$/)/' ;;
    esac
    i=$((i+1))
done
mutate 12 's/^/¬(/;s/$/)/'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h1 :/s/(72 : Int)/(73 : Int)/'
mutate 2 '$s/(200 : Int)/(201 : Int)/'
mutate 3 '/h22 :/s/(72 : Int)/(73 : Int)/'
mutate 4 '/h50 :/s/(0 : Int) ≤ w0.f_content_length/(-1 : Int) ≤ w0.f_content_length/'
mutate 5 '/h65 :/s/(-2 : Int)/(-1 : Int)/'
mutate 6 '/h79 :/s/(-2 : Int)/(-1 : Int)/'
mutate 7 '/h1 :/s/(72 : Int)/(73 : Int)/'
mutate 8 '$s/true/false/'
mutate 9 '/h68 :/s/(-2 : Int)/(-1 : Int)/'
mutate 10 '/h82 :/s/(-2 : Int)/(-1 : Int)/'
mutate 11 '/h91 :/s/(46 : Int), (48 : Int)/(46 : Int), (49 : Int)/'
mutate 12 's/(200 : Int)/(201 : Int)/g'
reject_changes
change_definition 1 '60s/(13 : Int)/(10 : Int)/'
change_definition 12 '63s/x0_start ≤ b0_j/x0_start ≥ b0_j/'
change_definition 12 '66s/x0_at + (4 : Int)/x0_at + (3 : Int)/'
change_definition 1 '71s/(13 : Int)/(12 : Int)/'
change_definition 2 '76s/(32 : Int)/(31 : Int)/'
change_definition 3 '81s/x0_end - x0_start/x0_start - x0_end/'
change_definition 6 '84s/18446744073709551615/18446744073709551614/'
change_definition 3 '89s/(-1 : Int)/(0 : Int)/'
change_definition 1 '92s/(65 : Int)/(66 : Int)/'
change_definition 4 '95s/x0_at + (1 : Int)/x0_at + (2 : Int)/'
change_definition 1 '100s/(9 : Int)/(10 : Int)/'
change_definition 8 '103s/x0_at + (1 : Int)/x0_at + (2 : Int)/'
change_definition 8 '108s/x0_at - (1 : Int)/x0_at - (2 : Int)/'
change_definition 10 '113s/(-4 : Int)/(-3 : Int)/'
change_definition 9 '116s/(58 : Int)/(59 : Int)/'
change_definition 5 '119s/(-2 : Int)/(-3 : Int)/'
change_definition 11 '124s/(7 : Int)/(6 : Int)/'
change_definition 2 '129s/(100 : Int)/(99 : Int)/'
change_definition 3 '132s/(599 : Int)/(499 : Int)/'
change_definition 5 '135s/(128 : Int)/(127 : Int)/'
change_definition 12 '138s/(57 : Int)/(56 : Int)/'
echo 'Verified twelve packet claims with renaming and alternate literals. Refused 24 statement edits and 21 changed declarations.'
