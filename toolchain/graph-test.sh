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
graph too-many-nodes '1,1025,1\n'
graph too-many-roots '1,1,513\n'
zeros=$(awk 'BEGIN {for(i=1;i<65;i++)printf ",0,0,0"}')
graph widest '65,1,1\n0,1\n0,0\n' "65,1,1,0$zeros\n"

# Full-width graphs with only one reached negative row. Unreached
# atoms are validated but do not take up space in the row arena.
wide() {
    awk -v n="$1" -v z="$zeros" 'BEGIN {
        print "65," n ",1"
        for(i=0;i<n;i++) print "1,0," i ",0" z
        print n-1 ",0"
    }'
}
graph wide-negative "$(wide 334)\n" "65,1,334,0$zeros\n"
graph lazy-negative "$(wide 335)\n" "65,1,335,0$zeros\n"
graph lazy-positive "$(wide 336)\n" "65,1,336,0$zeros\n"
graph lazy-malformed "$(wide 336 | sed '2s/1,0,0,0/1,1,0,0/')\n"

# Reach three groups of full-width rows on separate branches. Each
# split stores both polarities of its atom. The shared arena contains
# the reserved contradiction row, four split rows and all three groups.
# 336 rows fit in 65,534 words. A 337th must fail without partial output.
arena() {
    awk -v n="$1" -v z="$zeros" '
        function group(size, i, top) {
            for (i=0;i<size;i++) {
                print "1,0,1,0" z
                if (i==0) top=nextid++
                else {
                    print "3," top "," nextid
                    top=nextid+1
                    nextid+=2
                }
            }
            return top
        }
        BEGIN {
            print "65," (2*n+6) ",2"
            print "1,0,2,0" z
            print "1,0,3,0" z
            print "2,0"
            print "2,1"
            nextid=4
            a=group(110)
            b=group(110)
            c=group(n-220)
            print "4,3," b
            print "4,1," c
            print "3," nextid "," (nextid+1)
            print "4,2," a
            print "4,0," (nextid+2)
            print (nextid+3) ",1"
            print (nextid+4) ",1"
        }'
}
arena_rows=$(awk -v z="$zeros" 'BEGIN {
    for (i=0;i<110;i++) rows=rows ",0,1,0" z
    print "65,0,2,0" z rows
    print "65,1,3,0" z ",0,3,0" z rows
    print "65,1,3,0" z ",1,4,0" z rows ",0,1,0" z
}')
graph full-arena "$(arena 331)\n" "$arena_rows\n"
graph exhausted-arena "$(arena 332)\n"

# Reach the first and last atoms, whose adjacent rows can share the
# 63 zero coefficients. Check the first after negating the last.
gap=$(awk 'BEGIN {for (i=1;i<64;i++) printf ",0,0,0"}')
first="0,0,0,0,3,1$gap"
last="0,0,0$gap,1,9,0"
shared=$(awk -v a="$first" -v b="$last" 'BEGIN {
    print "65,336,2"
    for(i=0;i<168;i++) {print "1," a; print "1," b}
    print "0,1"
    print "335,0"
}')
graph shared-zero-rows "$shared\n" "65,1,1,0$gap,0,9,0,$first\n"
# The sign of a nonzero coefficient is significant even if its low
# word is zero. A negative zero in the first row remains malformed.
graph shared-invalid-zero "$(printf '%s' "$shared" | sed '2s/0,3,1/1,0,0/')\n"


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

# All node slots must be reachable. The newest atom fills the final
# assignment stack slot after the constants. Flipping its truth leaves
# a satisfiable branch and must fail the original arithmetic checker.
at_limit=$(awk 'BEGIN {
    print "1,1024,1"
    for(i=0;i<1023;i++) print "0,1"
    print "1,1,9,0"
    print "1023,1"
}')
graph final-stack-slot "$at_limit\n" '1,1,9,0\n'
direct final-stack-slot 0 '[[1]]' "$at_limit\n"
direct final-stack-false 1 '[[1]]' "$(printf '%s' "$at_limit" | sed '$s/1023,1/1023,0/')\n"
graph final-stack-bad-root "$(printf '%s' "$at_limit" | sed '$s/1023,1/1024,1/')\n"
graph final-gate-self-reference "$(printf '%s' "$at_limit" | sed 's/^1,1,9,0$/2,1023/')\n"
over=$(awk 'BEGIN {
    print "1,1025,1"
    for(i=0;i<1024;i++) print "0,1"
    print "1,1,9,0"
    print "1024,1"
}')
graph beyond-last-node "$over\n"
direct beyond-last-node 1 '[[1]]' "$over\n"

# The unchanged 512 roots assign 513 OR gates through one AND.
# Both children remain unknown until the first queued split.
queued=$(awk 'BEGIN {
    print "1,516,512"
    print "1,1,5,0"
    print "1,1,8,0"
    for(i=2;i<=514;i++) print "4,0,1"
    print "3,2,3"
    for(i=4;i<=515;i++) print i ",1"
}')
graph across-old-queue "$queued\n" '1,1,5,0\n1,0,4,0,1,8,0\n'
direct across-old-queue 0 '[[1],[0,1]]' "$queued\n"
direct swapped-weights 1 '[[1],[1,0]]' "$queued\n"
graph too-many-root-records "$(printf '%s' "$queued" | sed '1s/,512$/,513/')\n515,1\n"

# Compile a small adapter for both inputs to the direct graph reader.
# Feed its results to the graph and direct binaries above.
cat > "$tmp/main.mkt" <<'MKT'
mod records;
mod lower;
mod statement;
mod branches;
mod witness;
mod bundle;
mod digest;
mod files;
use records::record_graph;
use lower::statement_graph;
use branches::read_graph_packet;

fn main() -> u8 uses io, alloc {
    let mut s: Vec<u8> = vec_new();
    let mut g: Vec<u8> = vec_new();
    let loaded = read_graph_packet(&mut s, 1048577);
    if !loaded || s.len() == 0 { return 1; }
    if s[0] == 123 {
        let parsed = record_graph(&s, b"\"x\"", b"\"e\"", &mut g);
        if !parsed { return 1; }
    } else {
        let lowered = statement_graph(&s, false, &mut g);
        if !lowered { return 1; }
    }
    print_bytes(&g);
    return 0;
}
MKT
set -- records lower statement branches witness bundle digest files
for module in records lower statement bundle digest files; do
    cp "$here/tools/$module.mkt" "$tmp/"
    if [ -f "$here/tools/$module.spec.mkt" ]; then cp "$here/tools/$module.spec.mkt" "$tmp/"; fi
done
"$here/input.sh" "$tmp" "$@" > "$tmp/generate.mkt"
"$compiler" < "$tmp/generate.mkt" > "$tmp/generate.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/generate.c" -o "$tmp/generate"

record() {
    awk -v n="$1" -v roots="$2" 'BEGIN {
        printf "{\"evidence\":\"e\",\"graph\":{\"columns\":[],\"nodes\":["
        for(i=1;i<n;i++) printf "[\"constant\",true],"
        printf "[\"atom\",[\"-9\"]]],\"roots\":["
        for(i=0;i<roots;i++) printf "%s[%d,true]", (i==0?"":","), n-1
        printf "]},\"id\":\"x\"}"
    }'
}
refuse() {
    rc=0
    "$tmp/generate" < "$tmp/source" > "$tmp/g" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$tmp/g" ]; then echo "Graph input accepted for $1" >&2; exit 1; fi
}
record 1024 1 > "$tmp/source"
"$tmp/generate" < "$tmp/source" > "$tmp/g"
printf '%s\n' "$at_limit" > "$tmp/expected"
cmp "$tmp/expected" "$tmp/g"
record 1025 1 > "$tmp/source"
refuse record-node-count
record 1 513 > "$tmp/source"
refuse record-root-count

# n distinct inequalities, their n negations, 2n-1 gates and a true
# conclusion reach exactly 4n nodes. Exercise former internal sentinel
# values 513 and 514 as valid formula IDs, then the new hard boundary.
formula() {
    awk -v n="$1" -v extra="$2" '
    function tree(a, n, neg,  m) {
        if(n == 1) return (neg ? "¬" : "") "(x0_x ≤ (" a " : Int))"
        m = int(n/2)
        return "(" tree(a,m,neg) " ∧ " tree(a+m,n-m,neg) ")"
    }
    BEGIN {
        term = tree(0,n,0) " ∨ " tree(0,n,1)
        if(extra == 1) term = "¬(" term ")"
        if(extra == 2) term = "(" term ") ∧ (x0_x ≤ (" n " : Int))"
        if(extra == 3) term = tree(0,n,0)
        printf "∀ (x0_x : Int),\n  (h1 : %s) →\n  True", term
    }'
}
lowered() {
    formula "$1" "$2" > "$tmp/source"
    "$tmp/generate" < "$tmp/source" > "$tmp/g"
    [ "$(head -n 1 "$tmp/g")" = "2,$3,2" ]
    graph "lowered-$3" "$(cat "$tmp/g")\n" '2,1,1,0,0,0,0\n'
    direct "lowered-$3" 0 '[[1]]' "$(cat "$tmp/g")\n"
}
lowered 128 0 512
lowered 128 1 513
lowered 128 2 514
lowered 256 0 1024
# Fit 512 distinct atoms and 511 gates with a single binder. All
# stored rows retain the same width, including the final atom.
lowered 512 3 1024
formula 513 3 > "$tmp/source"
refuse lowerer-overfull-tree
formula 256 1 > "$tmp/source"
refuse lowerer-node-count

# The conclusion introduces the right binder first. Reusing the same
# atom after seeing the left binder must not change its identity. Emit
# in declaration order, filling the missing column with a zero.
printf '%s' '∀ (x0_a : Int) (x0_b : Int),
  (h1 : x0_a ≤ (9 : Int)) →
  (h2 : x0_b ≤ (3 : Int)) →
  (x0_b ≤ (3 : Int)) ∧ (x0_a ≤ (9 : Int))' > "$tmp/source"
"$tmp/generate" < "$tmp/source" > "$tmp/g"
printf '3,3,3\n1,0,3,0,0,0,0,1,1,0\n1,0,9,0,1,1,0,0,0,0\n3,0,1\n0,1\n1,1\n2,0\n' > "$tmp/expected"
cmp "$tmp/expected" "$tmp/g"

# The premise matches a prefix of the conclusion's row. Conflating
# them would prove this false implication (take a = 3 and b = 1).
printf '%s' '∀ (x0_a : Int) (x0_b : Int),
  (h1 : x0_a ≤ (3 : Int)) →
  ((x0_a + x0_b) ≤ (3 : Int))' > "$tmp/source"
"$tmp/generate" < "$tmp/source" > "$tmp/g"
graph unequal-spans "$(cat "$tmp/g")\n" '3,1,4,0,0,1,0,0,1,0,0,3,0,1,1,0,0,0,0\n'
direct unequal-spans 1 '[[1]]' "$(cat "$tmp/g")\n"

# Use all 63 binders. The first 63 atoms occupy 4,158 words and
# each following atom occupies 128. Only 308 more fit in 43,680 words.
packed() {
    awk -v n="$1" '
    function tree(a,n, m) {
        if(n==1) return "(x0_b" (a<63?a:62) " ≤ (" a " : Int))"
        m=int(n/2)
        return "(" tree(a,m) " ∧ " tree(a+m,n-m) ")"
    }
    BEGIN {
        printf "∀"
        for(i=0;i<63;i++) printf " (x0_b%d : Int)", i
        printf ",\n  (h1 : %s) →\n  True", tree(0,n)
    }'
}
packed 371 > "$tmp/source"
"$tmp/generate" < "$tmp/source" > "$tmp/g"
awk -F, '
    NR==1 && $0!="64,742,2" {exit 1}
    $1==1 && NF>2 {
        if(NF!=193 || $2!=0 || $3!=n || $4!=0) exit 1
        for(i=0;i<63;i++) {
            k=5+3*i; want=(i==(n<63?n:62))
            if($k!=want || $(k+1)!=want || $(k+2)!=0) exit 1
        }
        n++
    }
    END {if(n!=371) exit 1}
' "$tmp/g"
packed 372 > "$tmp/source"
refuse lowerer-atom-capacity
echo 'Direct graph expansion and replay checks passed'
