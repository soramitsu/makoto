#!/bin/sh
# Golden bytes from the three original sample renderers and both sets of
# release controls. Synthetic receipts exercise the renderer only.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${S1_OPEN_DRIVER:-}" ]; then
    sh "$here/build.sh" "$tmp"
    S1_OPEN_DRIVER=$tmp/target/debug/s1_open_cases
fi
case $S1_OPEN_DRIVER in /*) exe=$S1_OPEN_DRIVER;; *) exe=$PWD/$S1_OPEN_DRIVER;; esac
cd "$tmp"
reject() {
    if "$exe" "$@" > out 2> err || [ -s out ]; then
        echo "Accepted altered input $*" >&2
        exit 1
    fi
    grep -qx 'invalid S1 release or sample' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
plan=$here/plans.json
"$exe" action tools | jq -e '
    .compiler == "397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3" and
    .observer == "cfd30c1073c8d266aab94b52d31535387f16a8790cc91974e371c0b1ccb2c914"
' >/dev/null
reject plan unknown "$plan"
for edit in '.loans.cases.swap+=1' '.loans.blocks=64' '.loans.boundary[3]=4294967296' \
            '.loans.module="Unknown"' 'del(.loans.cases.entry)'; do
    jq -c "$edit" "$plan" > bad
    reject plan loans bad
done
printf 'start\ndef octets : test\ndef entry := rest\n' > program
printf 'skip\ndef Goal0.goal : test\nend Makoto.S1.CoreVC.Native.Test\n' > release
printf 'skip\ntheorem manifest_encoded : proof\nend Makoto.S1.CoreVC.Native.Test\n' > manifest
printf 'theorem base_hash : demo\ntheorem front : test (64*64) (n := 64)\n' > binding
mkdir -p sample/arith.evidence
for i in 0 1 2 3; do
    printf '{"weights":[[0,%s,1],[]]}\n' "$i" > "sample/arith.evidence/$(printf '%064d' "$i")"
done
for family in loans boxes combined; do
    "$exe" plan "$family" "$plan" > cases
    case $family in
        loans)
            module=OpenLoans; n=3
            matches cases 388af78885adf4f2f6d3bdc51d67bca20d2e4ffc663953766df6e1404f6a1b15
            expected=a0812980ff3911517e7d788c018d4f7dc68f207edd8b68153f22767c47352e36;;
        boxes)
            module=OpenBoxes; n=2
            matches cases b632d4b264b320a5e06a2fb2834d7a25e01a9106886db54507ceafe3d0f76614
            expected=92cf7275549cae37e5509e1df5f6c9eab5a3695f223924ceaef61f12bc4d0b5a;;
        combined)
            module=Combined; n=4
            matches cases 7490c5e9dfa1a39f592f3cc203ab309606227aaeef36ae708de9e3471f212610
            expected=c183aaeee0f3680bd817293d4d61f9413adfcca52a04475f47b6238ba46a6472;;
    esac
    jq -cn --argjson n "$n" '{
        base:"sha256:000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
        obligations:[range($n)|{evidence:("sha256:"+("0"*63)+tostring)}]}' > original
    cp original sample/arith.ofuda
    set -- sample "$family" "$plan" sample program release manifest binding "$here/$module.lean.in" "$here/Case.lean.in"
    "$exe" "$@" > modules
    matches modules "$expected"
    for edit in 'del(.obligations[0])' '.base|=sub("0001";"0xyz")' '.base="sha256:aa"' \
                '.obligations[0].evidence="sha256:"+("A"*64)' '.obligations[0].evidence="sha256:"+("0"*63)+"9"'; do
        jq -c "$edit" original > sample/arith.ofuda
        reject "$@"
    done
    cp original sample/arith.ofuda
    for file in program release manifest binding; do
        mv "$file" intact
        printf 'no marked source span\n' > "$file"
        reject "$@"
        mv intact "$file"
    done
done
echo 'Matched 17 release plans and 24 Lean modules. Rejected changed spans, tags and inventories.'

# Only Combined takes its control labels from the goal inventory.
for key in split cycle recursion pass rotate descend; do
    case $key in
        split|cycle|recursion)
            family=boxes; dir=linear; fixture=$here/../render/fixtures/Linear.json;;
        *)
            family=combined; dir=combined; fixture=$here/controls.json;;
    esac
    case $key in
        split) set --; expected=15b4c52e95d21976394114065ca9ccbbd024814c4b886528799c34e0f7c866b1;;
        cycle) set --; expected=8443b9afc90555c5d9f83628711935304d1471a0d095818fc33b7c0930c33a52;;
        recursion) set --; expected=c58ad4417f2514a2e06b5f58f5312d39925b339cd78162a10d169b5cfcb822f2;;
        pass)
            set -- main::pass#s1.postcondition.1 main::forward#s2.assert.1 \
                main::forward#s7.postcondition.1 main::forward#s10.postcondition.1
            expected=000619ecbd06992e927bf87368401f2075c37767a2d99bac94e3486d9c333a98;;
        rotate)
            set -- main::exchange#s3.postcondition.1 main::exchange#s3.postcondition.2 \
                main::rotate#s3.termination.1 main::rotate#s9.overflow.1 main::rotate#s11.assert.1 \
                main::main#s3.assert.1 main::main#s4.assert.1
            expected=9d2741ae8727daca6d3f7d8ab5722bedf92c5df9a40414969049ac3dafb56de2;;
        descend)
            set -- main::write#s1.postcondition.1 main::descend#s2.overflow.1 main::descend#s3.termination.1 \
                main::descend#s4.postcondition.1 main::descend#s6.assert.1 main::descend#s9.postcondition.1
            expected=f56b792f3ef6b2efe9f461a1b62dc143024105de80d3778b7dd294cae9674cd4;;
    esac
    jq -cn --args '{goals:[$ARGS.positional[]|{id:.}]}' "$@" > inventory
    source=$here/../$dir/$key.mkt
    set -- controls "$family" "$plan" "$key"
    "$exe" "$@" "$source" "$fixture" inventory > edits
    matches edits "$expected"
    cat "$source" "$source" > duplicate
    reject "$@" duplicate "$fixture" inventory
    reject "$@" program "$fixture" inventory
    if [ "$family" = combined ]; then
        jq 'del(.goals[0])' inventory > short
        reject "$@" "$source" "$fixture" short
    fi
done
echo 'Matched 23 false goals and 10 invalid ownership edits. Rejected missing or duplicate edits.'

# Exercise the metadata reader without relying on a historic compiler.
# The fabricated evidence below tests file binding only. The full driver
# also checks every statement and witness with receipt_identity.
mkdir -p bundle/arith.evidence
for file in hosts.json definitions.txt main.spec.mkt Kamotsu.lock Kamotsu.toml; do
    : >"bundle/$file"
done
printf image >bundle/arith
printf abc >bundle/main.mkt
printf '{}' >bundle/core.json
id=baca26f089e3e2e4f24b550835c8062c7db9cad9aa6d2be7251408267b99c6b4
key=bd7583edb6fc60a03038e23c6e26407de3b35f75827c67c597c4cfbe2cfc766a
printf '{}' >"bundle/arith.evidence/$key"
cat >bundle/inventory.json <<EOF
{"core":"sha256:$id","rules":2,"goals":[{"id":"g","digest":"d","class":"assert"}]}
EOF
cat >bundle/arith.ofuda <<EOF
{"core":"sha256:$id","summary":{"total":1,"proved":1,"assumed":0,"open":0},"stage":"S0",
"toolchain":{"ukehi_rules":2,"saniwa_profile":"makoto-linear/4"},"assumptions":[],
"entry_points":["main"],"environment":["env"],"interfaces":["interface"],
"artifact":{"digest":"sha256:e365cbb4700a20e2f555a6e1080e2c6c226caaabdacc765b78a36c94aabf1ae5"},
"obligations":[{"id":"g","goal":"d","class":"assert","status":"proved","axioms":[],"depends_on":[],"evidence":"sha256:$key"}]}
EOF
set -- identity sample bundle bundle/main.mkt 1
"$exe" "$@" open > identity
pin=$(jq -er '.archive' identity)
"$exe" "$@" "$pin" > again
cmp identity again
reject "$@" "$id"
reject identity counter bundle bundle/main.mkt
cp bundle/arith.ofuda original
for edit in '.stage="S1"' '.summary.open=1' '.obligations[0].class="other"' \
            '.obligations[0].depends_on=["a"]' '.other=[1]' '.entry_points=[]'; do
    jq "$edit" original >bundle/arith.ofuda
    reject "$@" open
done
cp original bundle/arith.ofuda
: >bundle/arith.evidence/.hidden
reject "$@" open
rm bundle/arith.evidence/.hidden
printf ' ' >>"bundle/arith.evidence/$key"
reject "$@" open
reject action compiler original
reject action observer original
reject action trace original
mkdir probes
"$exe" action counter probes "$here/../LoanCounter.mkt" > plan
test "$(wc -l <plan)" -eq 3
grep -q 'p.right.bytes\[6\] =' probes/proof0
reject action counter probes "$here/../LoanCounter.mkt"
cat >errors <<'EOF'
{"kind":"diagnostic","severity":"error","code":"K0201","message":"open `g`"}
{"kind":"diagnostic","severity":"error","code":"K0301"}
EOF
"$exe" action refused g errors
reject action refused h errors
reject action refused O0804 errors
echo '{"kind":"diagnostic","severity":"error","code":"O0804"}' >tamper
"$exe" action refused O0804 tamper
cat tamper >>errors
reject action refused g errors
"$exe" producers boxes "$here/.." >scripts
"$exe" prior-controls boxes "$here/.." >refusals
jq -e 'keys == ["open_boxes_example","open_boxes_release"]' scripts >/dev/null
jq -e 'keys == ["open_boxes_controls"]' refusals >/dev/null
echo 'Checked archive completeness, source identity, producer pins, release edits and diagnostic refusals.'
