#!/bin/sh
# Replay two direct-call families, a paired register trace and both observers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/closure_trials"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
digest() {
    shasum -a 256 "$1" | cut -c1-64
}
modes="$here/../initial_bank/modes.json"
jq -nc '[range(0;2573) | "zexecute_\(.)"]' >symbols
# Two records per target within each family. The second record in a
# pair is the trace log and must never determine the direct invocation.
jq -nr 'range(0;2573) | "\(.) 0 execute_\(.) 1 u . end -1 bank 0\n\(.) 1 traced 1 u . end -1 bank 0"' >direct
dd if=/dev/zero of=commands bs=560 count=2573 2>/dev/null
cat commands commands >all
jq -nr 'range(0;2573) | "\(.) 0"' >empty
cat >traffic <<'TRAFFIC'
0 2 W 0 32 W 1 171
1 3 W 0 32 W 0 33 W 1 172
2 2 W 0 33 W 1 171
3 2 W 0 33 W 1 172
4 2 W 0 34 W 1 173
5 3 R 0 0 R 1 0 R 1 0
6 2 W 0 33 R 1 0
7 1 W 18446744073709551615 0
8 1 R 18446744073709551615 0
TRAFFIC
tail -n +10 empty >>traffic
"$bin" plan symbols all direct commands traffic direct commands empty >plan.json
test "$(digest plan.json)" = bce6ef28178fbe1a1d95132e15cfb89ce690281990bb6f30d41b0f4b5dfc2aad
jq -e '.[1][-3:]==[[4,5],[4,6],[7,8]]' plan.json >/dev/null
"$bin" wire plan.json "$modes" >wire.bin
test "$(digest wire.bin)" = 30458a745396389a0a479c4ae3683532ca46cb2547523907baf100576e6dc481
sed 's/execute_0 /execute_1 /' direct >bad
reject plan symbols all bad commands traffic direct commands empty
head -c 279 commands >bad
reject plan symbols all direct commands traffic direct bad empty
for edit in 's/^0 2 W/0 3 W/' 's/W 0 32/W x 32/' 's/W 0 32/W 0 256/' '1d'; do
    sed "$edit" traffic >bad
    reject plan symbols all direct commands bad direct commands empty
done
printf '%s\n' '[[0,32],[1,171],[18446744073709551615,32]]' >image
printf '%s\n' '0 32' '1 171' '18446744073709551615 32' >expected
"$bin" image image >actual
cmp expected actual
echo '[[0,256]]' >bad
reject image bad

jq -cn '[[range(0;3) | [0,[.]+[range(0;32)|0],"execute_\(.) 1 u"]],[[0],[1,2]]]' >reduce
for edit in '.[0][1][0]=4' '.[1][0]=[0,1,2]' '.[1][1]=[1,3]'; do
    jq -c "($edit) + [[]]" reduce >bad
    reject wire bad "$modes"
done
echo '["R0","PSTATE"]' >keys
jq -r '.[] | "\(.) reg R0 i0 reg PSTATE f ."' "$modes" >plain
cat >>plain <<'LINES'
0 0 0 execute_0 1 u end 7 reg R0 i0 reg PSTATE t .
1 0 0 execute_1 1 u end -1 reg R0 i1 reg PSTATE f .
2 0 1 execute_2 1 u end 1 reg R0 i1 reg PSTATE t .
LINES
"$bin" reduce reduce "$modes" keys plain >compressed
test "$(digest compressed)" = bebd543fdd219f91d4330b69aaac02b2b85d5b8d8fe5521ce6bb5b7fc67482bf
for edit in '1d' '1s/R0/R1/' 's/end -1/end 7/' 's/2 0 1/2 0 0/' 's/end 7/end 0/' \
        's/execute_0/execute_1/' 's/end 1 reg R0/end 1 reg R1/' "\$d" "\$s/ \.$//"; do
    sed "$edit" plain >bad
    reject reduce reduce "$modes" keys bad
done

# Project the same two concrete plugin source files that the host passes.
awk -v bank="$here/../concrete_bank.ml" '
    /^let driver _/ { while ((getline row < bank)>0) print row; print "" }
    /^  execute state$/ { print "  execute_bank state;" }
    { print }
' "$here/../concrete_sail.ml" >template
"$bin" plugin template "$here/../closure_state.ml" >compare.ml
test "$(digest compare.ml)" = b07d6c4af7df4384ae47b97e6996bac3433381bb9e61c1af26e4a0a1475ad9fe
for edit in 's/let run_bank/let other/' 's/let access op args/let access/' \
        's/Hashtbl.add seeds/Hashtbl.add altered/' 's/read_seeds/altered/'; do
    sed "$edit" template >bad
    reject plugin bad "$here/../closure_state.ml"
done
printf '%s\n' '/* observer */' 'static void record_byte(void) {}' '' 'void write_mem(void) {}' >wrapped
{ echo '/* observer */'; cat "$here/Observer.c.in"; echo; echo 'void write_mem(void) {}'; } >expected
"$bin" observe wrapped "$here/Observer.c.in" >observed
cmp expected observed
for edit in 's/record_byte/record/' 's/write_mem/write/'; do
    sed "$edit" wrapped >bad
    reject observe bad "$here/Observer.c.in"
done
echo 'Checked 5,146 direct calls, three pair choices, a register trace and two observers.'

# Ten complete reset images, 5,146 single calls and 480 two-call
# sequences. The generator writes only the seeds and the changes.
jq -cn '[range(0;1387) | "R\(.)"]+["SPERecordData","TSTATE","_Z","__ExclusiveMonitorSet"]' >registers
jq -r '.[] as $m | "\($m)" +
    ([range(0;1387) | " reg R\(.) i\(.+$m)"] | join("")) +
    " reg SPERecordData v64 b8:0 b8:0 reg TSTATE r1 A b1:0 reg _Z b2048:0 reg __ExclusiveMonitorSet f ."' \
    "$modes" >seeds
jq -c '. as $m | [range(0;32) | 0] as $args |
    [[range(0;5146) | [$m[.%10],[.%2573]+$args,"execute_\(.%2573) 3 i32 i2 i1"]],
     ([range(0;5146) | [.]] + [range(0;480) | [.,.+10]])]' "$modes" >calls
jq -r '. as $m | range(0;6106) as $n |
    (if $n < 5146 then 0 else (($n-5146)%2) end) as $phase |
    (if $n < 5146 then $n else ((($n-5146)/2|floor)+10*$phase) end) as $i |
    (if $n >= 5146 or $n%7 == 0 then -1 else [-1,1,6,7][$n%4] end) as $tag |
    "\($n) \($m[$i%10]) \($phase) execute_\($i%2573) 3 i32 i2 i1 end \($tag)" +
    (if $n%3 == 0 then " reg R0 i-7" else "" end) +
    (if $n%5 == 0 then " reg _Z b2048:e101221" else "" end) +
    (if $n%17 == 1 then " reg __ExclusiveMonitorSet t" else "" end) + " ."' "$modes" >bank
set -- expand calls "$modes" registers seeds
"$bin" "$@" bank >expanded
test "$(digest expanded)" = 5dcc83a992f726a68685ecbf81c0f6c922876c27cd76b422cfd33e96c9a83494
for edit in '1s/i-7/i0/' '1s/R0 i-7/R1 i4 reg R0 i2/' '1s/R0 i-7/R0 i1 reg R0 i2/' \
    '1s/R0/unknown/' '1s/0 0 0 /0 1 0 /' '1s/end -1/end 2/' '1s/ \.$//'; do
    sed "$edit" bank >bad
    reject "$@" bad
done
sed '1s/R1 /K1 /' seeds >bad
reject expand calls "$modes" registers bad bank
"$bin" controls seeds bank >controlled
test "$(digest controlled)" = b90cd2d1965d54db874a9d2dbf76ea7c2cd3017624c006215ce8a993b2425e5b
sed '1s/v64 b8:0/v64 b8:1/' seeds >bad
reject controls bad bank
sed '1s/ end -1 / end 1 /' bank >bad
reject controls seeds bad
jq -c '.[1]' expanded >outcomes
jq -r 'to_entries[]|"\(.key) 12 0 2 3 \(.value)"' outcomes >verdicts
head -1 controlled | jq -r 'to_entries[]|"\(.key+6106) 0 0 0 0 FAILED outcome Failure(\"\(.value)\")"' >>verdicts
test "$("$bin" verdicts outcomes verdicts)" = '{"calls":0,"reads":12212,"steps":73272,"writes":18318}'
for edit in '1s/12/0/' '1s/ok/bad/' 's/missing predecessor/unrelated/' "\$d"; do
    sed "$edit" verdicts >bad
    reject verdicts outcomes bad
done

# Blank memory must lose the first read. Resetting before the second
# phase must lose the last of two competing writes.
echo '[[[0],[1,2]],[[18446744073709551615,11],[4,7]]]' >memory
printf '0 R 18446744073709551615 11\n1 W 4 9\n1 W 4 10\n2 R 4 10\n2 R 4 10\n' >native
cat >answers <<'END'
{"R":3,"W":2,"changed":2,"forwarded":2,"nonzero":3,"observing_pairs":1}
[[["R",18446744073709551615,11]],[["W",4,9],["W",4,10]],[["R",4,10],["R",4,10]]]
END
for mode in memory atomic-memory; do
    "$bin" "$mode" memory native >actual
    cmp answers actual
    for edit in '1s/11/12/' 's/615/616/' '2s/9/256/' '4s/^2/0/' '4s/10/9/' '4,5d'; do
        sed "$edit" native >bad
        reject "$mode" memory bad
    done
done
sed '1d' native >bad
reject memory memory bad
"$bin" atomic-memory memory bad >/dev/null
echo 'Reconstructed 6,106 register snapshots and checked controls, outcomes and ordered byte traffic.'
