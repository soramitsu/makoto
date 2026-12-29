#!/bin/sh
# Selected statements and original declarations from the independent
# kaigi_zk archive eacdcf3ff7b13e9643374ee78c79a24ab3864c8b8c9feaa8d5b96a29ed88495b.
set -eu
derive=$1
coverage=archive-coverage-v279
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-statements.XXXXXXXX")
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

write_field() {
    sep=''
    while IFS= read -r part || [ -n "$part" ]; do
        printf '%s%s' "$sep" "$part"
        sep='
'
    done
    printf '\000'
}

pack() {
    write_field < "$work/key$1"
    write_field < "$2"
}

fixture() {
    total=$2
    pin=$3
    labels=$4
    gzip -dc "$here/maintainer/statements/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v275 archive-coverage-v277; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 49 .* open 49$' "$work/out"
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
    count=$1
    check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total $count .* open $count$" "$work/out"
    check 1 "$coverage" "$work/changed" "$pin"
}

start_batch() {
    sed "$1" "$work/defs" > "$work/changed"
    if [ -n "$1" ] && cmp -s "$work/defs" "$work/changed"; then exit 1; fi
    printf '\000' >> "$work/changed"
}

changed_equation() {
    start_batch "$1"
    shift
    for item do pack "$item" "$work/$item" >> "$work/changed"; done
    reject_changes "$#"
}

fixture claims 49 4648f4af0cb9200406c217218767be6a56517618e4f5bc8c661f9a7676cd0440 \
    'statement_match 6 statement_range 5 statement_policy 1 statement_lane 10 statement_route 2 statement_example 7 statement_domain 7 statement_result 11' \
    's/kaigi_statement/records/g;s/T_Action/T_Kind/g;s/T_Authorization/T_Membership/g;s/T_Usage/T_Activity/g;s/sf_/sf_custom_/g;s/x0_/x0_arg_/g'
# Keep all 49 headers, assumptions and identities. Negate the entire
# conclusion of each statement, preserving both typed sets of binders.
tr '\000' '\037' < "$work/claims" | awk '
    BEGIN { RS = "\037" }
    NR == 1 || NR % 2 == 0 { printf "%s\037", $0; next }
    {
        n = split($0, lines, "\n")
        for (i = 1; i < n; i++) printf "%s\n", lines[i]
        sub(/^  /, "", lines[n])
        if (n > 1) printf "  "
        printf "¬(%s)\037", lines[n]
    }
' | tr '\037' '\000' > "$work/changed"
reject_changes 49

# Keep the conclusions while changing premises, and try different
# receivers, branches, counters, assignments and lane positions.
start_batch ''
mutate 1 '$s/v_HostEnd => (3 : Int)/v_HostEnd => (18446744073709551616 : Int)/g'
mutate 2 '/h1 :/s/(255 : Int)/(256 : Int)/'
mutate 3 '/h2 :/s/f_nullifier/f_commitment/g'
mutate 4 '/h2 :/s/f_usage_commitment/f_host_commitment/g'
mutate 5 '/h3 :/s/(200 : Int)/(201 : Int)/'
mutate 6 '/h3 :/s/(168 : Int)/(169 : Int)/'
mutate 7 '/h16 :/s/t0_5/t0_4/'
mutate 8 '/h3 :/s/v_HostCreate/v_Join/'
mutate 9 '/h5 :/s/v_Join/v_Leave/'
mutate 10 '/h7 :/s/v_Leave/v_Join/'
mutate 11 '/h9 :/s/v_HostEnd/v_HostCreate/'
mutate 12 '/h11 :/s/(3 : Int)/(2 : Int)/'
mutate 13 '/h31 :/s/(0 : Int)/(1 : Int)/'
# Replacing the true loop test by false contradicts the later bounds.
# Change the byte in the first write while retaining reachable indices.
mutate 14 '/h73 :/s/x0_a/x0_b/'
mutate 15 '/h54 :/s/(2 : Int)/(1 : Int)/'
mutate 16 '/h62 :/s/(3 : Int)/(2 : Int)/'
mutate 17 '/h37 :/s/false/true/'
mutate 18 '/h23 :/s/(0 : Int)/(1 : Int)/'
mutate 19 '/h65 :/s/x0_a/x0_b/'
mutate 20 '/h46 :/s/(2 : Int)/(1 : Int)/'
mutate 21 '/h54 :/s/(3 : Int)/(2 : Int)/'
mutate 22 '/h29 :/s/false/true/'
mutate 23 '/h12 :/s/true/false/'
mutate 24 '/h123 :/s/false/true/'
reject_changes 24

# Reject malformed, inconsistent, overstated or logically false
# closed claims, including changing every copy of a returned vector.
start_batch ''
mutate 25 's/(3 : Int) > (3 : Int)/(4 : Int) > (3 : Int)/'
mutate 26 's/^¬(//;s/)$//'
mutate 27 's/f_sequence := (0 : Int)/f_sequence := (1 : Int)/'
mutate 28 's/18446744073709551615/18446744073709551616/'
mutate 29 's/false = true/true = true/'
mutate 30 's/false = true/true = true/'
mutate 31 's/^¬(//;s/)$//'
mutate 32 's/(800 : Int)/(799 : Int)/g'
mutate 33 's/(some (\[(255 : Int)/(some ([(254 : Int)/g'
mutate 34 's/(some (\[(255 : Int)/(some ([(256 : Int)/g'
mutate 35 's/(some (\[(255 : Int)/(some ([(254 : Int)/'
mutate 36 's/f_network_id := (\[(255 : Int)/f_network_id := ([(256 : Int)/g'
mutate 37 's/f_sequence := (18446744073709551615 : Int)/f_sequence := (0 : Int)/g'
mutate 38 's/(200 : Int)/(199 : Int)/'
mutate 39 's/(800 : Int)/(801 : Int)/g'
mutate 40 's/(some (\[(255 : Int)/(some ([(256 : Int)/g'
mutate 41 's/(31 : Int)/(30 : Int)/g'
mutate 42 's/4294967295/4294967296/g'
mutate 43 's/(some (\[(0 : Int)/(some ([(1 : Int)/g'
mutate 44 's/(672 : Nat)/(673 : Nat)/g'
mutate 45 's/(672 : Nat)/(671 : Nat)/g'
mutate 46 's/f_duration_ms/f_billed_gas/'
mutate 47 's/(672 : Int)/(671 : Int)/g'
mutate 48 's/(some (\[(0 : Int)/(some ([(256 : Int)/g'
mutate 49 's/(168 : Int)/(167 : Int)/g'
reject_changes 25

# Bind the enumerated constructors, record identities and all field
# types. Domain checks do not rely on the column implementation.
changed_equation '80s/v_Leave/v_Exit/' 1 3 5 7 8 9 10 11 12 13 14 15 16 17 23 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41
changed_equation '88s/List Int/Int/' 3 5 12 13 14 15 16 17 23 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41
changed_equation '98s/f_nullifier/f_unused/' 3 5 13 14 15 16 17 23 32 33 34 35 36 37 38 39 40 41
changed_equation '110s/: Int/: List Int/' 4 6 18 19 20 21 22 24 42 43 44 45 46 47 48 49
changed_equation '118s/f_usage_commitment/f_other/' 4 6 18 19 20 21 22 24 42 43 44 45 46 47 48 49

# Reject changes to the named helper equations and the domain, base
# case, recursion index, placement and modulus of the column steps.
changed_equation '226s/(2 : Int)/(4 : Int)/' 3 5 12 13 14 15 16 17 23 27 28 29 30 31 33 35 37 38 40 41
changed_equation '229s/f_subject_id/f_host_id/' 12 27 28 29 30 31 33 35 37 38 40 41
changed_equation '232s/(255 : Int)/(511 : Int)/' 3 4 5 6 13 14 15 16 17 18 19 20 21 22 23 24 33 35 37 38 40 41 43 45 46 48 49
changed_equation '235s/x0_row/x0_at/' 3 4 5 6 13 14 15 16 17 18 19 20 21 22 23 24 33 35 37 38 40 41 43 45 46 48 49
changed_equation '238s/f_subject_id/f_host_id/' 5 13 14 15 16 17 23 33 35 37 38 40 41
changed_equation '241s/f_segment_index/f_billed_gas/' 6 18 19 20 21 22 24 43 45 46 48 49
changed_equation '244s/(200 : Int)/(199 : Int)/' 5 13 14 17 33 35 37 38 40 41
changed_equation '249s/(672 : Nat)/(671 : Nat)/' 6 18 19 22 43 45 46 48 49
changed_equation '244s/(x0_n - (1 : Int))/(x0_n - (2 : Int))/g' 5 13 14 17 33 35 37 38 40 41
changed_equation '249s/(b3_at + (2 : Int))/(b3_at + (1 : Int))/g' 6 18 19 22 43 45 46 48 49
changed_equation '244s/(256 : Int)/(255 : Int)/' 5 13 14 17 33 35 37 38 40 41
