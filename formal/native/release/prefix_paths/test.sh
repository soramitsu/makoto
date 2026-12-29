#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/prefix_paths
else
    bin=$1
fi

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo 'Unexpected prefix acceptance' >&2
        exit 1
    fi
    grep -Fxq 'invalid linked prefix check' "$temp/error"
}

# Expected hashes were measured with the independent Python decoders.
xxd -r -p "$here/prefix.hex" > "$temp/body"
test "$(digest "$temp/body")" = 84e597f7de06ec9a6fb079a4570458fba5ad98fe7f13d5db765c403b55db51ca
"$bin" audit "$temp/body" > "$temp/audit"
test "$(digest "$temp/audit")" = 5788dd5a1b693209b952fa0061cc45fe8b07b300942d51e1c31dbb2aa569daf9
axioms=$here/../../core_axioms.lean.inc
"$bin" signed "$temp/body" "$axioms" > "$temp/signed"
jq -jr '.[0]' "$temp/signed" > "$temp/PrefixImage.lean"
test "$(digest "$temp/PrefixImage.lean")" = 43473ff5ec7de62abd53f9e00ab82f90e9319e4cd21798a3ff397645bb85f1c5
jq -es '.[0][1:]==.[1][1:]' "$temp/audit" "$temp/signed" > /dev/null
: > "$temp/empty"
reject signed "$temp/body"
reject signed "$temp/body" "$temp/empty"
reject signed "$temp/body" "$axioms" "$axioms"
jq '.[2]' "$temp/audit" > "$temp/seen"
"$bin" container "$temp/body" "$here/bounds.lean.inc" > "$temp/container"
test "$(digest "$temp/container")" = 25238a766ea3cbfb07d4724276f951377a7d6e080f25c7ad54ad78865945e9ca
model=$here/../prefix_flow.lean.inc
"$bin" flow "$temp/body" "$temp/seen" "$model" > "$temp/flow"
test "$(digest "$temp/flow")" = dfb24faa93238d98ca1c9c549cbf488b6b7a2fe7212d47043c78e566f5244995
"$bin" controls "$temp/body" "$temp/seen" "$model" > "$temp/controls"
test "$(digest "$temp/controls")" = 21c6df52d50f1b7a84242c8398a57972afaf921e8eaa2463d16248b3c8246adc
"$bin" wrappers "$here/wrappers.json" > "$temp/wrappers"
jq -e '. == {"payload::read_length":3,"payload::read_count":3}' "$temp/wrappers" > /dev/null
for edit in '.prefix+=4' '.binding=""' '.read_length.code[0]+=1' '.read_length.code[1]+=1' \
            '.read_length.code[2]+=1' '.read_count.code[0]+=1' '.read_count.code[1]+=1' '.read_count.code[2]+=1'; do
    jq "$edit" "$here/wrappers.json" > "$temp/edit"
    reject wrappers "$temp/edit"
done
sed '$d' "$here/prefix.hex" | xxd -r -p > "$temp/edit"
reject audit "$temp/edit"
reject signed "$temp/edit" "$axioms"
reject container "$temp/edit" "$here/bounds.lean.inc"
jq 'del(.[0])' "$temp/seen" > "$temp/missing"
reject flow "$temp/body" "$temp/missing" "$model"
reject controls "$temp/body" "$temp/missing" "$model"
reject flow "$temp/body" "$temp/seen" "$here/bounds.lean.inc"

# At every word record either the rejection or the exact changed projection.
# Some projected terms are malformed and should fail only in Lean.
record() {
    if "$bin" "$@" > "$temp/out" 2> "$temp/error"; then
        digest "$temp/out"
    else
        test "$?" = 1
        test ! -s "$temp/out"
        grep -Fxq 'invalid linked prefix check' "$temp/error"
        echo reject
    fi
}
i=0
while [ "$i" -lt 134 ]; do
    awk -v line="$((i+1))" '
        NR==line {
            digit=index("0123456789abcdef",substr($0,2,1))
            $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
        }
        { print }
    ' "$here/prefix.hex" | xxd -r -p > "$temp/edit"
    record audit "$temp/edit" >> "$temp/lift-edits"
    if [ "$i" -eq 47 ]; then
        jq -jr '.[0]' "$temp/out" > "$temp/Changed.lean"
    fi
    record container "$temp/edit" "$here/bounds.lean.inc" >> "$temp/container-edits"
    record flow "$temp/edit" "$temp/seen" "$model" >> "$temp/flow-edits"
    i=$((i+1))
done
test "$(digest "$temp/lift-edits")" = 7613e1f483b3eecaaad1ad82a825ce20298df5f9fbe09e2dee91006d361a7d2d
test "$(digest "$temp/container-edits")" = b27e47d7e84a47e13798ddb21b44f2233fafc7ec8043e5a28e9ed06ed621bc37
test "$(digest "$temp/flow-edits")" = d731dbbf9b60ef985e309a62953feba49bd1ccfa2aca1e7ea8395536374281c9
echo 'Matched all 402 single-bit checks, 13 named controls and both tail calls'

if [ "${PREFIX_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    jq -jr '.[0]' flow > PrefixFlow.lean
    {
        echo 'import Lean'
        echo 'set_option maxHeartbeats 4000000'
        jq -r '.[1]' audit container
    } > PrefixDigits.lean
    for mod in PrefixImage PrefixFlow PrefixDigits; do
        lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
    done
    # This edit feeds a cursor to a bit expression. The lift preserves
    # the changed term and Lean refuses it before a theorem can be used.
    if lean -j1 -DwarningAsError=true Changed.lean > changed.log 2>&1; then exit 1; fi
    grep -q 'Changed.lean:4:.*error:' changed.log
    echo 'Lean accepted the fixed value, reachability and digit lemmas'
fi
