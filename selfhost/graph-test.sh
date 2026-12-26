#!/bin/sh
# Expand independently supplied direct graphs and check the same rows in
# process. These tests start after source lowering and column selection.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-graph.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
[ "$(tail -n 1 "$kernel")" = 'fn main() {}' ] || exit 1
cp "$here/tools/witness.mkt" "$here/tools/witness.spec.mkt" "$here/tools/branches.spec.mkt" "$tmp/"
cat "$here/tools/branches.mkt" > "$tmp/branches.mkt"
sed '$d' "$kernel" >> "$tmp/branches.mkt"
for tool in graph direct; do
    cp "$here/tools/$tool.mkt" "$tmp/main.mkt"
    "$here/input.sh" "$tmp" branches witness > "$tmp/$tool.mkt"
    "$compiler" < "$tmp/$tool.mkt" > "$tmp/$tool.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/$tool.c" -o "$tmp/$tool"
done

# Require exact output, including no partial matrices on rejection.
graph() {
    printf '%b' "$2" > "$tmp/input"
    printf '%b' "${3:-}" > "$tmp/expected"
    want=1
    if [ "$#" = 3 ]; then want=0; fi
    status=0
    "$tmp/graph" < "$tmp/input" > "$tmp/actual" || status=$?
    if [ "$status" != "$want" ] || ! cmp "$tmp/expected" "$tmp/actual"; then
        echo "Graph expansion failed for $1 (got $status, expected $want)" >&2
        exit 1
    fi
}

# The actual one-weight direct case expr::@example3#d.example.2 from the
# bootstrap release, with the same identities as replay-test.sh.
base=sha256:ea29ea675b91424f141440cb89f7823450de10415dae0543edfd2960f4a7557a
goal=sha256:21afe5c1d6a81e6603df8c93195ef81abd486f2ab6422b53805566d8de43847b
id='expr::@example3#d.example.2'
prefix=$(printf '{"base":"%s","goal":"%s","id":"%s","profile":"makoto-linear/4","translation":"direct","weights":' "$base" "$goal" "$id")
direct() {
    printf '%s\n%s\n%s\n%s%s}\n%b' "$base" "$goal" "${5:-$id}" "$prefix" "$3" "$4" > "$tmp/input"
    status=0
    "$tmp/direct" < "$tmp/input" > "$tmp/actual" || status=$?
    if [ "$status" != "$2" ] || [ -s "$tmp/actual" ]; then
        echo "Graph replay failed for $1 (got $status, expected $2)" >&2
        exit 1
    fi
}

closed='1,2,1\n0,0\n0,1\n1,0\n'
graph impossible "$closed" '1,1,1,0\n'
direct released 0 '[[1]]' "$closed"
direct changed-identity 1 '[[1]]' "$closed" 'expr::@example3#d.example.1'
direct changed-root 1 '[[1]]' '1,2,1\n0,0\n0,1\n1,1\n'
direct trailing-input 1 '[[1]]' "${closed}0"
direct noncanonical-weight 1 '[[01]]' "$closed"

# Exercise the assignment stack, split order and both polarities.
two='1,3,1\n1,0,3,0\n1,0,8,0\n'
graph and-all "${two}3,0,1\n2,1\n" '1,0,8,0,0,3,0\n'
graph and-split "${two}3,0,1\n2,0\n" '1,1,4,0\n1,0,3,0,1,9,0\n'
graph or-split "${two}4,0,1\n2,1\n" '1,0,3,0\n1,1,4,0,0,8,0\n'
graph iff-split "${two}5,0,1\n2,0\n" '1,0,3,0,1,9,0\n1,1,4,0,0,8,0\n'
graph not '2,2,1\n1,0,0,0,1,1,0\n2,0\n1,1\n' '2,1,1,0,0,1,0\n'
graph contradictory-roots '2,1,2\n1,0,0,0,1,1,0\n0,0\n0,1\n' '2,1,1,0,0,0,0\n'
graph carry '1,1,1\n1,0,18446744073709551615,0\n0,0\n' '1,1,0,1\n'
graph borrow '1,1,1\n1,1,0,1\n0,0\n' '1,0,18446744073709551615,0\n'
graph min '1,1,1\n1,1,0,9223372036854775808\n0,0\n' '1,0,18446744073709551615,9223372036854775807\n'
graph max '1,1,1\n1,0,18446744073709551615,9223372036854775807\n0,0\n' '1,1,0,9223372036854775808\n'

# x <= 2 and (x >= 3 or x >= 4). Changing the upper bound admits x = 3.
split='2,4,2\n1,1,3,0,0,1,0\n1,0,2,0,1,1,0\n1,1,4,0,0,1,0\n4,0,2\n3,1\n1,1\n'
graph opposite "$split" '2,0,2,0,1,1,0,1,3,0,0,1,0\n2,0,2,0,1,1,0,0,2,0,1,1,0,1,4,0,0,1,0\n'
direct split 0 '[[1,1],[1,0,1]]' "$split"
direct false 1 '[[1,1],[1,0,1]]' "$(printf '%s' "$split" | sed 's/1,0,2,0/1,0,3,0/')"
direct weight-change 1 '[[1,1],[1,0,2]]' "$split"
direct row-count 1 '[[1,1],[1,1]]' "$split"
direct missing-branch 1 '[[1,1]]' "$split"
direct extra-branch 1 '[[1,1],[1,0,1],[1]]' "$split"

# x >= 0, y >= x, y <= -1 already form a negative cycle. Keep that
# prefix intact for the checker before splitting the unrelated disjunction.
cycle='3,6,4\n1,0,0,0,0,1,0,0,0,0\n1,0,0,0,1,1,0,0,1,0\n1,1,1,0,0,0,0,1,1,0\n'
cycle="${cycle}1,0,2,0,0,1,0,0,0,0\n1,0,3,0,0,1,0,0,0,0\n4,3,4\n5,1\n2,1\n1,1\n0,1\n"
graph cycle "$cycle" '3,0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,1,0,1,1,0,0,0,0,1,1,0\n'
direct cycle 0 '[[1,1,1]]' "$cycle"

graph empty ''
graph no-rows '1,1,1\n0,1\n0,1\n'
graph missing-root '1,1,1\n0,1\n'
graph late-error '1,1,2\n0,1\n0,0\n0,2\n'
graph missing-lf '1,1,1\n0,1\n0,0'
graph trailing "${closed}\n"
graph unknown-tag '1,1,1\n6,1\n0,0\n'
graph self-reference '1,1,1\n2,0\n0,0\n'
graph forward-reference '1,2,1\n2,1\n0,1\n0,0\n'
graph bad-root '1,1,1\n0,1\n1,0\n'
graph bad-column-count '2,1,1\n1,1,1,0\n0,1\n'
graph bad-sign '1,1,1\n1,2,1,0\n0,1\n'
graph negative-zero '1,1,1\n1,1,0,0\n0,1\n'
graph too-negative '1,1,1\n1,1,1,9223372036854775808\n0,1\n'
graph too-positive '1,1,1\n1,0,0,9223372036854775808\n0,1\n'
graph overflow-negation '2,1,1\n1,0,0,0,1,0,9223372036854775808\n0,0\n'
graph word-overflow '1,1,1\n1,0,18446744073709551616,0\n0,1\n'
graph leading-zero '01,1,1\n0,1\n0,0\n'
graph too-wide '66,1,1\n0,1\n0,0\n'
graph too-many-nodes '1,513,1\n'
graph too-many-roots '1,1,513\n'
zeros=$(awk 'BEGIN {for(i=1;i<65;i++)printf ",0,0,0"}')
graph widest '65,1,1\n0,1\n0,0\n' "65,1,1,0$zeros\n"

# Full-width graphs with only one reached negative row. The row for
# the last atom must be derived from its value. No space remains for
# a negation with 335 stored rows. Refuse that input without output.
wide() {
    awk -v n="$1" -v z="$zeros" 'BEGIN {
        print "65," n ",1"
        for(i=0;i<n;i++) print "1,0," i ",0" z
        print n-1 ",0"
    }'
}
graph wide-negative "$(wide 334)\n" "65,1,334,0$zeros\n"
graph exhausted-negative "$(wide 335)\n"
graph exhausted-positive "$(wide 336)\n"

# The last assignment is visited first. Preserve all 128 row positions.
rows() {
    awk -v n="$1" 'BEGIN {
        print "1," n "," n
        for (i=1;i<=n;i++) print "1,1," i ",0"
        for (i=0;i<n;i++) print i ",1"
    }'
}
expected=$(awk 'BEGIN {printf "1"; for(i=128;i>0;i--)printf ",1,%d,0",i}')
graph most-rows "$(rows 128)\n" "$expected\n"
graph too-many-rows "$(rows 129)\n"

# Use independent disjunctions with non-unit variable coefficients so
# neither opposite pairs nor difference cycles shorten the traversal.
splits() {
    awk -v n="$1" 'BEGIN {
        print n+1 "," 3*n "," n
        for (i=0;i<n;i++) {
            for (k=2;k<=3;k++) {
                printf "1,0,0,0"
                for (j=0;j<n;j++) printf ",0,%d,0", (i==j?k:0)
                print ""
            }
            print "4," 3*i "," 3*i+1
        }
        for (i=0;i<n;i++) print 3*i+2 ",1"
    }'
}
splits 7 > "$tmp/input"
"$tmp/graph" < "$tmp/input" > "$tmp/actual"
[ "$(wc -l < "$tmp/actual")" -eq 128 ]
graph too-many-branches "$(splits 8)\n"
echo 'Direct graph expansion and replay checks passed'
