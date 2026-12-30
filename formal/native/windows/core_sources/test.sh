#!/bin/sh
# Exact ordered declarations and diagnostic controls for the Core proofs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    pkg=$tmp/windows/core_sources
    mkdir -p "$tmp/core_tree" "$pkg"
    cp -R "$here/../../core_tree/src" "$here/../../core_tree/Kamotsu.toml" "$tmp/core_tree/"
    cp -R "$here/src" "$here/Kamotsu.toml" "$pkg/"
    "${KAMOTSU:-kamotsu}" --package "$pkg" build >&2
    bin=$pkg/target/debug/core_sources
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    status=0
    "$bin" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || ! grep -Fxq 'invalid Core proof input' error; then
        echo "bad refusal for $*" >&2
        exit 1
    fi
}
accept() {
    "$bin" "$@" >result
    test "$(cat result)" = true
}

# Exercise both specification file order and the exact empty lines at
# the end of a file. The tree retains the order in the original bytes.
echo '{"mode":"spec","files":[["src/b.spec.mkt","780d0a0a"],["src/a.spec.mkt","cf80"]]}' >spec
printf '%s' '[("src/a.spec.mkt", [[207, 128]]), ("src/b.spec.mkt", [[120, 13], [], []])]' >expected
"$bin" spec >actual
cmp expected actual
for changed in 780a0a 780d0a 780d0a0a20 780d0a0a0a; do
    sed "s/780d0a0a/$changed/" spec >edited
    "$bin" edited >actual
    if cmp -s expected actual; then exit 1; fi
done
sed 's@src/b@src/a@' spec >bad
reject bad
echo '{"mode":"tree"}' >tree
echo '{"x":[true,false,0,null,"-7"]}' >input
printf '%s' '.obj [("x", .arr [.bool true, .bool false, .nat 0, .nil, .str "-7"])]' >expected
"$bin" tree input >actual
cmp expected actual
for value in '-1' '100000000000000000000' '1.0' '"\n"' '"©"' '"\\"' '"\""' '{"\"":0}' '["\\"]'; do
    printf '%s' "$value" >input
    reject tree input
done

for name in mask codec ledger fill search divrem transfer octet pair workspace; do
    jq -cn --arg name "$name" '
        {mode:"transcript",stage:"release",name:$name,
         log: (["contract_checked","release","validated","certified"] |
               map("\u0027"+$name+"_"+.+"\u0027 depends on axioms: [propext, Classical.choice, Quot.sound]"))}' >release
    accept release
    jq -c '.stage="contract" | .log=.log[:1]' release >contract
    accept contract
    sed 's/"contract"/"core"/;s/_contract_checked/_core/' contract >single
    accept single
    for edit in '.log|=reverse' '.log+=[.log[-1]]' '.stage="bad"' '.name="unknown"'; do
        jq -c "$edit" release >bad
        reject bad
    done
    for i in 0 1 2 3; do
        jq -c "del(.log[$i])" release >bad
        reject bad
        for wrong in sorryAx Lean.ofReduceBool; do
            jq -c --arg changed "$wrong" ".log[$i] |= sub(\"Quot.sound\";\$changed)" release >bad
            reject bad
        done
    done
    for edit in '.log=[]' '.log+=.log' '.log[0]="wrong"' '.log[0]|=sub("Quot.sound";"sorryAx")'; do
        jq -c "$edit" single >bad
        reject bad
    done
done
for equation in projectCore 'read files'; do
    jq -cn --arg e "$equation" '
      {mode:"rejection",expected:$e,status:1,stderr:"",
       stdout:("error: (kernel) declaration type mismatch, "+$e)}' >log
    accept log
    for edit in '.status=0' '.status=2' '.stderr="warning"' '.stdout="error: unknown import"' \
        '.stdout+=" error: timeout"' '.stdout|=split(", ")[0]' '.expected=(if .expected=="projectCore" then "read files" else "projectCore" end)' '.expected=""'; do
        jq -c "$edit" log >bad
        reject bad
    done
done
echo 'Checked the four release conclusions, Core and contract reports, kernel errors and proof literals.'
