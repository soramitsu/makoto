#!/bin/sh
# Two linked fixtures put the adapter before and after its target. Compare
# with the independent pre-port reports, word lists, and Lean source hashes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/batch_adapter
else
    bin=$1
fi
reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$tmp/out" 2>"$tmp/error"; then
        echo "accepted invalid adapter $1" >&2
        exit 1
    fi
    test ! -s "$tmp/out"
    grep -Fq "$reason" "$tmp/error"
}

check() {
    key=$1 start=$2 target=$3 hash=$4
    raw=$tmp/adapter
    xxd -r -p "$here/fixtures/$key.hex" >"$raw"
    "$bin" project "$start" "$target" "$raw" >"$tmp/project"
    cmp "$here/fixtures/$key.json" "$tmp/project"
    "$bin" controls "$start" "$target" "$raw" >"$tmp/controls"
    jq -e '. == {wrapper_bit_mutations:2464,wrapper_binding_mutations:3}' "$tmp/controls" >/dev/null
    template=$here/../AdapterCall.lean.in
    "$bin" call "$start" "$target" "$raw" "$template" >"$tmp/payload"
    head -n 1 "$tmp/payload" | cmp - "$here/fixtures/$key-call.json"
    tail -n +2 "$tmp/payload" >"$tmp/proof"
    test "$(shasum -a 256 "$tmp/proof" | cut -c1-64)" = "$hash"
    # Use the raw fixture as the image snapshot for the binding checks.
    pin=$(shasum -a 256 "$raw" | cut -c1-64)
    test "$("$bin" pinned "$pin" "$raw")" = "$pin"
    reject 'different pinned image' pinned "$pin" "$tmp/proof"
    jq -c --arg pin "$pin" '{address:.batch,image_sha256:$pin}' "$here/fixtures/$key-call.json" >"$tmp/entry"
    "$bin" call-entry "$start" "$target" "$raw" "$raw" "$tmp/entry" "$template" | cmp - "$tmp/payload"
    reject 'disconnected batch entry' call-entry "$start" "$target" "$raw" "$tmp/proof" "$tmp/entry" "$template"
    reject 'disconnected batch entry' call-entry "$start" "$((target+4))" "$raw" "$raw" "$tmp/entry" "$template"
    jq -nc --arg pin "$pin" '{adapter:$pin}' >"$tmp/manifest"
    test "$("$bin" sources "$tmp/manifest" "$tmp")" = ok
    "$bin" wrapper "$start" "$target" "$raw" "$here/../Wrapper.lean.in" >"$tmp/wrapper"
    test "$(shasum -a 256 "$tmp/wrapper" | cut -c1-64)" = cb619be4fd520b7716eb9c9297b08533a5b80f69fa2c44574aebbfe9ea86da84
    reject 'adapter instruction 71 expected BL' project "$start" "$((target+4))" "$raw"
    reject 'BL target out of range' project "$start" "$((target+1))" "$raw"
    reject 'unexpected adapter extent or call' call "$start" "$((target+4))" "$raw" "$template"
    reject 'unsupported adapter extent' project "$start" "$target" "$tmp/controls"

    set -- "$here/../AdapterGuard.lean" "$here/../DescriptorMemory.lean" "$here/../AdapterExit.lean"
    "$bin" spans "$raw" "$@" >"$tmp/spans"
    cmp "$tmp/spans" "$here/fixtures/spans.json"
    for site in 0:AdapterGuard 34:DescriptorMemory 72:AdapterExit; do
        cp "$raw" "$tmp/edit"
        printf '\000\000\000\000' | dd of="$tmp/edit" bs=4 seek="${site%:*}" conv=notrunc 2>/dev/null
        reject "${site#*:} linked words changed" spans "$tmp/edit" "$@"
    done
    cp "$tmp/edit" "$raw"
    reject 'changed source' sources "$tmp/manifest" "$tmp"
}
check after 4294968064 4294968372 33db0c1de05dfc10d77884ebc3ec436bf45110b0aa8bef0df3a6e947f91664fb
check before 4294968068 4294968064 bab274d48c3c887ec7c8b6dafa41ad2d07bd19686bfc61612603c04317ded340
jq -c '[.targets[] | "NiuePay.A64.AdapterCall." + .]' "$here/call.json" >"$tmp/names"
jq -r '.[] | "\u0027\(.)\u0027 depends on axioms: [propext]"' "$tmp/names" >"$tmp/log"
expected=$(jq -Rsc 'split("\n")[:-1]' "$tmp/log")
for mode in call-axioms axioms; do
    test "$("$bin" "$mode" "$tmp/names" "$tmp/log")" = "$expected"
    sed '1s/propext/sorryAx/' "$tmp/log" >"$tmp/incorrect"
    reject 'unexpected dependencies' "$mode" "$tmp/names" "$tmp/incorrect"
    sed '1d' "$tmp/log" >"$tmp/incorrect"
    reject 'unexpected dependencies' "$mode" "$tmp/names" "$tmp/incorrect"
    cat "$tmp/log" "$tmp/log" >"$tmp/incorrect"
    reject 'unexpected dependencies' "$mode" "$tmp/names" "$tmp/incorrect"
done
jq -r '.[] | "\u0027\(.)\u0027 does not depend on any axioms"' "$tmp/names" >"$tmp/empty"
jq -r '.[] | "\u0027\(.)\u0027 depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"' "$tmp/names" >"$tmp/wrapped"
for format in empty wrapped; do
    reject 'unexpected dependencies' call-axioms "$tmp/names" "$tmp/$format"
    "$bin" axioms "$tmp/names" "$tmp/$format" | jq -e 'length==10' >/dev/null
done
printf '[]' >"$tmp/none"
: >"$tmp/empty"
test "$("$bin" axioms "$tmp/none" "$tmp/empty")" = '[]'
reject 'unexpected dependencies' call-axioms "$tmp/none" "$tmp/empty"
reject 'unexpected dependencies' axioms "$tmp/names" "$tmp/empty"
printf '["M.first\\nM.second"]' >"$tmp/invalid"
printf "%s\n" "'M.first' depends on axioms: [propext]" "'M.second' depends on axioms: [propext]" >"$tmp/log"
reject 'unexpected dependencies' axioms "$tmp/invalid" "$tmp/log"
echo 'Checked both BL directions, 4,928 bit changes, guard, descriptors, return, entry and ten Lean dependencies.'
