#!/bin/sh
# Check direct arithmetic replay with externally supplied matrices. This test
# does not establish the association between source goals and matrix rows.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-replay.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ] || exit 1
cat "$here/tools/replay.mkt" > "$tmp/main.mkt"
sed '$d' "$kernel" >> "$tmp/main.mkt"
cp "$here/tools/witness.mkt" "$here/tools/witness.spec.mkt" "$tmp/"
"$here/input.sh" "$tmp" witness > "$tmp/replay.mkt"
"$compiler" < "$tmp/replay.mkt" > "$tmp/replay.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/replay.c" -o "$tmp/replay"

# Capture the one-weight direct envelope from makoto_seed.evidence/29cd8d11...b3a2.
base=sha256:ea29ea675b91424f141440cb89f7823450de10415dae0543edfd2960f4a7557a
goal=sha256:21afe5c1d6a81e6603df8c93195ef81abd486f2ab6422b53805566d8de43847b
id='expr::@example3#d.example.2'
prefix=$(printf '{"base":"%s","goal":"%s","id":"%s","profile":"makoto-linear/4","translation":"direct","weights":' "$base" "$goal" "$id")

check() {
    printf '%s\n%s\n%s\n%s%s}\n%b' "$base" "$goal" "${5:-$id}" "$prefix" "$3" "$4" > "$tmp/in"
    status=0
    "$tmp/replay" < "$tmp/in" || status=$?
    if [ "$status" -ne "$2" ]; then
        echo "Unexpected arithmetic replay status for $1 (got $status, expected $2)" >&2
        exit 1
    fi
}

check negative-constant 0 '[[1]]' '1,1,1,0\n'
check positive-constant 1 '[[1]]' '1,0,1,0\n'
check wrong-identity 1 '[[1]]' '1,1,1,0\n' 'expr::@example3#d.example.1'

# Synthetic matrices. Summing -3+x and 2-x yields -1. The equal case
# yields zero and the wrong weights leave a nonzero variable coefficient.
pair='2,1,3,0,0,1,0,0,2,0,1,1,0\n'
equal='2,1,2,0,0,1,0,0,2,0,1,1,0\n'
check cancellation 0 '[[1,1]]' "$pair"
check equality 1 '[[1,1]]' "$equal"
check changed-weight 1 '[[2,1]]' "$pair"
check multiple 0 '[[1,1],[1,1]]' "$pair$pair"
check false-second 1 '[[1,1],[1,1]]' "$pair$equal"
check missing-matrix 1 '[[1,1],[1,1]]' "$pair"
check extra-matrix 1 '[[1,1]]' "$pair$pair"
check changed-width 1 '[[1,1],[1]]' "${pair}1,1,1,0\n"
check wrong-rows 1 '[[1]]' "$pair"
check missing-cell 1 '[[1]]' '2,1,1,0\n'
check empty 1 '[[1]]' ''
check bad-sign 1 '[[1]]' '1,2,1,0\n'
check negative-zero 1 '[[1,0]]' '1,1,1,0,1,0,0\n'
check leading-zero 1 '[[1]]' '01,1,1,0\n'
check minus 1 '[[1]]' '1,1,-1,0\n'
check extra-byte 1 '[[1]]' '1,1,1,0\nx'
check no-final-lf 1 '[[1]]' '1,1,1,0'
check noncanonical-weight 1 '[[9223372036854775808]]' '1,1,1,0\n'
check int-min 0 '[[9223372036854775807]]' '1,1,0,9223372036854775808\n'
check too-negative 1 '[[1]]' '1,1,1,9223372036854775808\n'
check too-positive 1 '[[1,0]]' '1,1,1,0,0,0,9223372036854775808\n'
check word-overflow 1 '[[1]]' '1,1,18446744073709551616,0\n'

# The production direct translator allows 64 variables plus the constant.
rows=$(awk 'BEGIN {for(i=1;i<=128;i++)printf "%s1", (i==1?"":",")}')
cells=$(awk 'BEGIN {for(i=1;i<=128;i++){printf ",1,1,0"; for(j=1;j<65;j++)printf ",0,0,0"}}')
check largest 0 "[[$rows]]" "65${cells}\n"
wide=$(awk 'BEGIN {printf "66,1,1,0"; for(i=1;i<66;i++)printf ",0,0,0"}')
check too-wide 1 '[[1]]' "${wide}\n"
echo 'Direct arithmetic replay checks passed'
