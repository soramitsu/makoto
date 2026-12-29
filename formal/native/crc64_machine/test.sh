#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build
    tool="$temp/target/debug/crc64_machine"
else
    test "$#" = 1
    tool=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"

reject() {
    if "$tool" "$@" > out; then
        echo "unexpectedly accepted $edit" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s out
}

xxd -r -p "$here/../release/link_marks/crc.hex" > copy.code
xxd -r -p "$here/string.hex" > string.code
for name in copy string; do
    code="$name.code"
    facts="$here/$name-edges.json"
    "$tool" layout "$code" > "$name.layout"

    # Recreate the original observer's entry and tail coverage from the
    # function, relocated constants and ABI alone. Do not give it the
    # expected reachability set or mutation count.
    jq 'del(.entry_tail,.edge_controls) + {loops:[]}' "$facts" > meta
    if [ "$name" = copy ]; then
        base=48264
        echo ffffffffffffffff0000000000000000 | xxd -r -p > seed
        expected='[[46928,16]]'
    else
        base=4295373304
        : > seed
        expected='[]'
    fi
    printf '[[%s,"%s"]]\n' "$base" "$(tr -d '\n' < "$here/test/table.hex")" > table
    "$tool" seed-range "$code" table meta > query
    test "$(cat query)" = "$expected"
    "$tool" mutations "$code" table meta seed > edges
    jq -jcsS '.[0]' "$facts" | cmp - edges
    "$tool" observe "$code" table meta seed > edges
    jq -jcsS '.[0].edge_controls=0 | .[0]' "$facts" | cmp - edges
    "$tool" progress "$code" table meta seed > "$name.progress"
    if [ "$name" = copy ]; then
        "$tool" read "$code" table meta seed > copy.read
        "$tool" stores "$code" table meta seed > copy.stores
        echo feffffffffffffff0000000000000000 | xxd -r -p > altered
        edit="wrong vector initializer"
        reject observe "$code" table meta altered
    else
        edit="stores without a copying ABI"
        reject stores "$code" table meta seed
    fi
    edit="wrong table address"
    jq '.[0][0]+=8' table > altered
    reject observe "$code" altered meta seed
    edit="nonlinear table"
    jq '.[0][1]|="01"+.[2:]' table > altered
    reject observe "$code" altered meta seed
    edit="wrong save pair"
    cp "$code" altered
    echo ea2bbe6d | xxd -r -p | dd conv=notrunc of=altered bs=4 seek=0 2>/dev/null
    reject observe altered table meta seed
    "$tool" controls "$code" "$facts" > packet
    sed -n '1p' packet | jq -cS . > "$name.report"
    sed '1d' packet > "$name.controls"
    jq -e '.mutation_checks==47 and (.checked_ranges|length)==21' "$name.report" >/dev/null
    jq '.edge_controls=0' "$facts" > clean
    "$tool" prove "$code" clean > packet
    sed '1d' packet > "$name.prove"
    sed -n '1p' packet | jq -cS . > clean-report
    jq -cS '.mutation_checks=0' "$name.report" | cmp - clean-report
    for edit in '.entry_tail|=.[1:]' '.entry_tail[0]=1' '.entry_tail+=[16384]' \
                '.edge_controls=8' '.image_sha256="abc"' '.start+=1' '.symbol="_unknown"'; do
        jq "$edit" "$facts" > changed
        reject controls "$code" changed
    done
    edit="wrong CRC64 ABI"
    jq 'if .symbol=="_mk_crc64_update" then .symbol="_mk_crc64_xz_copy" else .symbol="_mk_crc64_update" end' "$facts" > changed
    reject controls "$code" changed
    edit="control count in ordinary proof"
    reject prove "$code" "$facts"
    # Skip a required coefficient or insert an indirect branch.
    for edit in '1f2003d5' '00001fd6'; do
        cp "$code" changed
        if [ "$edit" = '1f2003d5' ]; then pc=4; else pc=0; fi
        echo "$edit" | xxd -r -p | dd conv=notrunc of=changed bs=4 seek="$pc" 2>/dev/null
        reject layout changed
    done
done
# The small Core has one function and one local specification. The saved
# checked wrapper still points to 42776. Use a dummy helper for this ABI
# test, with the code itself as the byte sequence bound by the receipt.
core="$here/test/core.json"
wrapper="$here/test/wrapper.json"
printf '[[42776,"%s"]]\n' "$(xxd -p copy.code | tr -d '\n')" > helper
hash=$(shasum -a 256 copy.code | cut -d' ' -f1)
jq --arg hash "$hash" '.image_sha256=$hash | .function_start=42776' copy.report > receipt
"$tool" wrapper "$core" "$wrapper" helper copy.code receipt > protected
jq -e '.reachable_words==15 and .mutation_checks==5 and .name=="frame::crc64_xz"' protected >/dev/null
for edit in '.fns+=.fns' '.spec_fns=[]' '.fns[0].params[1].mode="Ref"' \
            '.fns[0].ret.Int="U32"' '.fns[0].ensures[0].prop.kind.Binary[2].kind.Call[0]=1' \
            '.fns[0].ensures[0].prop.kind.Binary[2].kind.Call[1][0].kind.View.kind.Local=2'; do
    jq "$edit" "$core" > altered
    reject wrapper altered "$wrapper" helper copy.code receipt
done
for edit in '.entries["frame::crc64_xz"].base+=4' '.entries["frame::crc64_xz"].code[3]+=32'; do
    jq "$edit" "$wrapper" > altered
    reject wrapper "$core" altered helper copy.code receipt
done
for edit in '.image_sha256="wrong"' '.function_start+=4' '.whole_routine_words-=1' '.symbol="different"'; do
    jq "$edit" receipt > altered
    reject wrapper "$core" "$wrapper" helper copy.code altered
done
shasum -a 256 -c <<'SUMS'
fae2b917aac267df1d7a83a9aa95df99d0f2b75a3d413dd10c4a6aabc4b568fd  copy.stores
8e6125a9b9974ee7affa886a488ebb3bf8b6200263fb2d36a68869c10723aa9f  copy.read
4a48fd6dd0d00dd9edfe025802aa733801a9eb849c7963eaedd5850908b73052  copy.progress
5daba53fa60a7fb5f91e26f386a9f84156b68901ea10ed1f0e4838360c4f2d8f  string.progress
1afb2eb88f081f7efc2a264a2b8d22f1b7f0b2caf1275e6da06a1a3ac472d4e6  copy.layout
b198ead73141e0b8bcf34e4b2c6cce4e3a22c0d3fc84091e7e276f8a1615c70a  copy.report
eef432bc47d17a3cc4bcbb2d4038a3819a56ce9d5db76f0ec97f8d9432781668  copy.controls
caf3ecbc94aa7ef7b4f3b74f568839ee6b1c97f83d6a174f3be066799add3a50  copy.prove
8400f4bbd710991ce98281dd1a200d1d6ee5c79f49b81b2631623fb60d4c095d  string.layout
e7852240d599a2b982aeaeb970b19a50f22edf09aef09e10eb4894192e1b8c6d  string.report
6e0e2b795358774111ef25306ee90acf5760dc8e3cbbc8c033309565533672d8  string.controls
fad59881f666a1beed419126333908c967b875cd58cc6f0de6c73c7cf7778d53  string.prove
SUMS
echo 'Matched both CRC64 layouts and receipts, four Lean programs, affine traces and 42 refusals.'

if [ "${CRC64_MACHINE_CHECK_LEAN:-0}" = 1 ]; then
    lean_root="$here/../../lean"
    export LEAN_PATH="$temp:$lean_root/.lake/build/lib/lean"
    mkdir -p audit/Norito
    for module in Crc64Machine Crc64Residual Crc64Schedule; do
        lean -j1 -DwarningAsError=true -R "$lean_root" -o "audit/Norito/$module.olean" \
            "$lean_root/audit/Norito/$module.lean"
    done
    for name in copy string; do
        cp "$name.controls" Crc64Image.lean
        lean -j1 -DwarningAsError=true -R . -o Crc64Image.olean Crc64Image.lean
        leanchecker Crc64Image
    done

    # Flip a coefficient bit. The stride shape is still present, but
    # the kernel must reject the positive execution theorem.
    cp copy.code changed
    echo 6fc4a3f2 | xxd -r -p | dd conv=notrunc of=changed bs=4 seek=275 2>/dev/null
    "$tool" controls changed "$here/copy-edges.json" > packet
    sed '1d' packet > WrongCRC.lean
    if lean -j1 -DwarningAsError=true -R . WrongCRC.lean > wrong.log 2>&1; then
        echo 'accepted a changed CRC64 coefficient' >&2
        exit 1
    fi
    grep -q 'execute true copyWords = some (expected true)' wrong.log
    grep -q 'is false' wrong.log
fi
