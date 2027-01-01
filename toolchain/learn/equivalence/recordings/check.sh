#!/bin/sh
# Exercise Learn's production proof functions with the independent Core,
# request and result archives recorded at 776a4a1c0. Each answer is either
# the certificate before command metadata, or the complete refusal text.
# No code from the port that originally read these fixtures is linked.
set -eu
[ "$#" -le 1 ] || { echo 'usage: check.sh [COMPILER]' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
cases=$root/toolchain/equivalence/cases
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-recordings.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "learn recordings: $*" >&2; exit 1; }
program=$tmp/compare
sh "$here/build.sh" "${1:-$root/target/toolchain/makoto-seed}" "$program"

mkdir "$tmp/cores" "$tmp/answers"
for file in cores cores-limits; do
    tar -xzf "$cases/$file.tar.gz" -C "$tmp/cores"
done
tar -xzf "$cases/answers.tar.gz" -C "$tmp/answers"
requests=$(awk '$3 == "refine" { refine++ } END { print NR, refine }' "$tmp"/answers/*.requests)
answers=$(awk '$1 == "yes" { yes++ } $1 == "no" { no++ } END { print NR, yes, no }' "$tmp"/answers/*.answers)
[ "$requests" = '12799 2632' ] && [ "$answers" = '12799 2926 9873' ] || fail 'unexpected archive counts'

programs=0
errors=0
witnesses=0
for file in "$tmp"/answers/*.requests; do
    name=${file##*/}
    name=${name%.requests}
    expected=$tmp/answers/$name.answers
    if ! "$program" "$tmp/cores/$name/core.json" "$file" > "$tmp/out"; then
        echo "request failed for $name" >&2
        errors=$((errors+1))
    elif ! cmp "$expected" "$tmp/out" >&2; then
        echo "different answers for $name" >&2
        diff "$expected" "$tmp/out" | head -6 >&2
        errors=$((errors+1))
    else
        # These strict witnesses used to lose the high unsigned input and
        # print null. Pin the value in addition to the full comparison.
        case "$name" in
            w-u64|w-usize|w-u64-most)
                input=9223372036854775808
                if [ "$name" = w-u64-most ]; then input=18446744073709551615; fi
                sed -n '5p' "$tmp/out" | grep -Fq '"strict_witness":{"encoding":"core-input-bits-v1","inputs":['"$input"'],' \
                    || fail "missing unsigned input in $name"
                witnesses=$((witnesses+1))
                ;;
        esac
    fi
    programs=$((programs+1))
done
[ "$programs" = 566 ] || fail "expected 566 programs, found $programs"
[ "$errors" = 0 ] || fail "mismatches in $errors programs"
[ "$witnesses" = 3 ] || fail "expected three unsigned witness cases"

# The separate interpreter run was recorded once per certified pair and
# once per certified refinement request. Keep the counts of exhaustive
# runs separate from those based on edge cases and samples.
(
    cd "$tmp/answers"
    awk '
        FNR == 1 {
            if (file != "") {
                if ((getline line < file) != 0) exit 1
                close(file)
            }
            name = FILENAME
            sub(/\.answers$/, "", name)
            file = name ".requests"
            pair = 0
        }
        {
            if ((getline line < file) != 1) exit 1
            if ($1 != "yes") next
            if (line ~ /^[0-9]+ [0-9]+ refine /) print name "\t" line
            else if (!pair++) print name "\tpair"
        }
        END { if ((getline line < file) != 0) exit 1 }
    ' *.answers
) > "$tmp/certified"
record=$cases/independent.txt
cut -f3,4 "$record" > "$tmp/recorded"
sort "$tmp/certified" > "$tmp/expected"
sort "$tmp/recorded" | cmp - "$tmp/expected" || fail 'independent coverage differs from the certificates'
coverage=$(awk -F '\t' '
    $1 == "all inputs" { if ($4 == "pair") a++; else b++; next }
    $1 == "edges and samples" { if ($4 == "pair") c++; else d++; next }
    { exit 1 }
    END { print a, b, c, d }
' "$record")
[ "$coverage" = '173 549 126 121' ] || fail 'independent coverage counts changed'

# The reader must distinguish malformed input from a legitimate refusal.
refuse() {
    rc=0
    "$program" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    [ "$rc" -eq 2 ] && [ ! -s "$tmp/out" ] && [ -s "$tmp/err" ] || fail "unexpected response to invalid input $*"
}
core=$tmp/cores/s-add-wrap/core.json
request() { printf '%b' "$1" > "$tmp/request"; refuse "$core" "$tmp/request"; }
request ''
request '0 1\n'
request '0 1 return-value'
request '0 1 return\n'
request '0 1 return-value 2\n'
request '0 1 return-value \n'
request 'x 1 return-value\n'
request '0  1 return-value\n'
request '0 1 refine timed\n'
request '0 1 refine timed deadline=18446744073709551616\n'
printf '0 1 return-value\n' > "$tmp/request"
refuse "$core"
refuse "$core" "$tmp/request" more
head -c 1000 "$core" > "$tmp/short.json"
refuse "$tmp/short.json" "$tmp/request"
echo 'Learn matches 2926 certificates and 9873 refusals for 566 programs, including 2632 refinement requests.'
echo 'All three high unsigned witnesses match. Two use 9223372036854775808 and one uses 18446744073709551615.'
echo 'The independent interpreter covered 173 pairs and 549 refinements exhaustively and sampled 126 pairs and 121 refinements.'
