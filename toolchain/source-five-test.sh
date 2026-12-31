#!/bin/sh
# Selected statements and original declarations from the independent
# poly1305 archive 7e3fb3118b560670ff2162a29bc36e790e2b7ad3f417a76c100db2cd950b297a.
set -eu
derive=$1
coverage=archive-coverage-v267
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-five.XXXXXXXX")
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
    gzip -dc "$here/maintainer/five/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v263 archive-coverage-v265; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 91 .* open 91$' "$work/out"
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

fixture claims 91 91782c358f5e70882f6bcf977ae80cd39168c56eaafe3c59f7233d01cb1619a6 \
    'five_read 13 five_build 8 five_residue 3 five_layout 5 five_mark 3 five_mask 6 five_width 12 five_copy 8 five_round 5 five_record 28' \
    's/poly1305/packets/g;s/T_Mac/T_State/g;s/sf_/sf_trial_/g;s/x0_/x0_input_/g;s/b3_sum/b8_total/g'

# A valid weak bound, a smaller scale, a different in-range index and
# a different closed input with matching first entry and copied bytes.
start_batch ''
i=1
while [ "$i" -le 91 ]; do
    case $i in
        36) mutate 36 '$s/(268435456 : Int)/(268435457 : Int)/' ;;
        41) mutate 41 '/h16 :/s/(5 : Int)/(4 : Int)/' ;;
        73) mutate 73 '/h3 :/s/(0 : Int)/(4 : Int)/' ;;
        91) mutate 91 's/(133 : Int)/(134 : Int)/g;s/(12506757 : Int)/(12506758 : Int)/g;s/(27 : Int)/(33 : Int)/g' ;;
        *) pack "$i" "$work/$i" >> "$work/changed" ;;
    esac
    i=$((i+1))
done
positive "$work/changed"

# Keep all 91 headers, assumptions and identities. Negate the entire
# conclusion of each statement, including the binder-free example.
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
reject_changes 91

# Weaken an essential upper bound, alter an index, multiply by zero
# or a larger positive value, or remove a required word range.
start_batch ''
mutate 36 '/h20 :/s/(1 : Int)/(5 : Int)/'
mutate 41 '/h16 :/s/(5 : Int)/(6 : Int)/'
mutate 42 '/h23 :/s/(5 : Int)/(0 : Int)/'
mutate 43 '/h30 :/s/(5 : Int)/(18446744073709551615 : Int)/'
mutate 46 '/h7 :/s/18446744073709551615/18446744073709551616/'
mutate 47 '/h8 :/s/(5 : Int)/(6 : Int)/'
mutate 49 '/h15 :/s/450359976158822400/900719925474099201/'
mutate 53 '/h13 :/s/134217728/134217729/'
mutate 73 '$s/68719476736/1/'
mutate 79 '$s/68719476736/134217727/'
mutate 88 '/h8 :/s/18446744073709551615/18446744073709551616/'
reject_changes 11

# Change the operator, mask, selected source, carry or output order.
start_batch ''
mutate 3 '$s/(15 : Int)/(16 : Int)/'
mutate 17 '$s/≤ (18446744073709551615 : Int)/≤ (0 : Int)/'
mutate 29 '/h46 :/s/16777216/33554432/'
mutate 32 '/h2 :/s/67108864/18446744073709551615/'
mutate 33 '/h29 :/s/16777216/16777217/'
mutate 34 '/h37 :/s/t8_1/t8_0/'
mutate 35 '/h14 :/s/ + / - /'
mutate 40 '/h90 :/s/ + / - /'
mutate 45 '/h131 :/s/t37_0, t39_0/t39_0, t37_0/'
mutate 52 '/h61 :/s/67108863/67108864/'
mutate 55 '/h25 :/s/68719476736/18446744073709551615/'
mutate 56 '/h49 :/s/ + / - /'
mutate 57 '/h26 :/s/67108864/134217728/'
mutate 78 '/h31 :/s/4294967295/4294967296/'
mutate 91 's/(12506757 : Int)/(12506758 : Int)/g'
reject_changes 15

# The guard in h16 and h17 requires x1_i < x0_count. Reversing h14
# contradicts this guard, so projection can still discharge the goal.
start_batch ''
mutate 59 '/h14 :/s/x1_i ≤ x0_count/x1_i ≥ x0_count/'
check 0 "$coverage" "$work/changed" "$(digest "$work/changed")"
grep -q '^total 1 .* projection 1 .* open 0$' "$work/out"

# Remove a domain bound or change one recursion or state transition.
start_batch ''
mutate 2 '/h2 :/s/(16 : Int)/(17 : Int)/'
mutate 8 '/h3 :/s/(16 : Int)/(17 : Int)/'
mutate 12 '/h4 :/s/f_buffered = (0/f_buffered = (1/'
mutate 13 '/h6 :/s/(16 : Int)/(15 : Int)/'
mutate 19 '/h3 :/s/(16 : Int)/(17 : Int)/'
mutate 20 '/h14 :/s/(0 : Int)/(134217728 : Int)/'
mutate 21 '/h3 :/s/(0 : Int)/(1 : Int)/'
mutate 22 '/h12 :/s/true/false/'
mutate 24 '/h18 :/s/true/false/'
mutate 26 '/h18 :/s/false/true/'
mutate 28 '/h12 :/s/false/true/'
mutate 30 '/h6 :/s/(0 : Int)/(1 : Int)/'
mutate 31 '/h28 :/s/(1 : Int)/(2 : Int)/'
mutate 58 '/h34 :/s/(1 : Int)/(2 : Int)/'
mutate 59 '/h5 :/s/(16 : Int)/(18446744073709551616 : Int)/'
mutate 61 '/h17 :/s/false/true/'
mutate 64 '/h20 :/s/(16 : Int)/(15 : Int)/'
mutate 67 '/h17 :/s/false/true/'
mutate 70 '/h21 :/s/(16 : Int)/(15 : Int)/'
mutate 80 '/h23 :/s/(1 : Int)/(2 : Int)/'
mutate 82 '/h6 :/s/true/false/'
mutate 85 '/h31 :/s/(1 : Int)/(2 : Int)/'
mutate 87 '/h18 :/s/false/true/'
mutate 89 '/h36 :/s/255/127/'
mutate 90 '/h42 :/s/256/128/'
mutate 91 's/(133 : Int)/(134 : Int)/g'
reject_changes 26

# Re-pin altered equations and ambiguous declarations separately.
changed_equation '12s/Int/Bool/' 20 22 25 61 68 83 91
changed_equation '18s/(4 : Int)/(3 : Int)/' 36 41 48 53 73 79 91
changed_equation '17,19H;$G' 36 41 73 91
changed_equation '21s/(16 : Int)/(15 : Int)/' 20 23 25 27 69 83 91
changed_equation '24s/16777216/33554432/' 1 91
changed_equation '27s/(4 : Int)/(5 : Int)/' 91
changed_equation '30s/x0_n - (1/x0_n - (2/' 2 30 31 84 85 91
changed_equation '35s/(252 : Int)/(253 : Int)/' 91
changed_equation '38s/16777216/16777217/' 33
changed_equation '41s/ + / - /' 35
changed_equation '44s/ \* / + /' 5 40
changed_equation '47s/(5 : Int)/(6 : Int)/' 45
changed_equation '50s/67108863/67108864/' 6 7 10 11 15 16 56
changed_equation '53s/(1 : Int)/(2 : Int)/' 7 10 11 15 56
changed_equation '56s/x0_n - (1/x0_n - (2/' 10 11 64
changed_equation '61s/x0_n - (1/x0_n - (2/' 8 9 58
changed_equation '66s/ + / - /' 23 25 27 61 72
changed_equation '69s/f_buffered := (0/f_buffered := (1/' 13 26 27 62
changed_equation '72s/f_buffered := x0_state.f_buffered/f_buffered := (0 : Int)/' 12 62 67 70 72
changed_equation '75s/(16 : Int)/(15 : Int)/' 71
changed_equation '78s/(16 : Int)/(15 : Int)/' 22 24 28
changed_equation '81s/(0 : Int)/(1 : Int)/' 82 87
changed_equation '84s/x0_n - (1/x0_n - (2/' 80
changed_equation '92s/(18 : Int)/(17 : Int)/' 78
changed_equation '95s/(256 : Int)/(128 : Int)/' 90
changed_equation '100s/255/127/' 19 89
echo 'Verified 91 arithmetic and record claims, renamed binders and alternative inputs. Refused changed claims, premises and declarations.'
