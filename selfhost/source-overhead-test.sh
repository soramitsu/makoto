#!/bin/sh
# Selected statements and original declarations from the independent
# chacha20poly1305 archive 7e0fc775fe89c57aad9131c2786064cef7bbbc3923512a0a49cb2166937a866b.
set -eu
derive=$1
coverage=archive-coverage-v269
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-overhead.XXXXXXXX")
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
    gzip -dc "$here/maintainer/overhead/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v265 archive-coverage-v267; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 4 .* open 4$' "$work/out"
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

fixture claims 4 b578db5b30a27d40d5254510fc2aab01470f9c867c48eca23ab5c4665898412e \
    'size_reject 1 size_append 1 size_prefix 1 size_forward 1' \
    's/chacha20poly1305/buffer/g;s/x0_aad_used/x0_count/g;s/x0_used/x0_size_in/g;s/b0_n/b7_size/g;s/b1_k/b2_ix/g;s/cr4/cr54/g;s/x0_out/x0_dest/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h45 :/s/true/false/'
mutate 2 '/h63 :/s/(Makoto.Seq.len x0_auth)/(15 : Int)/g'
mutate 3 '/h61 :/s/x0_len ≤ b0_k/x0_len < b0_k/'
mutate 4 '/h19 :/s/b0_n ≤ b1_k/b0_n < b1_k/'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '$s/x0_used + (16 : Int)/x0_used + (15 : Int)/g'
mutate 2 '$s/x0_used + (16 : Int)/x0_used + (17 : Int)/g'
mutate 3 '$s/b0_n + (16 : Int)/b0_n + (17 : Int)/'
mutate 4 '$s/x1_out = x0_out/x1_out = x0_input/'
reject_changes
echo 'Verified four buffer postconditions with renamed binders. Refused twelve altered guards, calls and conclusions.'
