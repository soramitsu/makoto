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
shasum -a 256 -c <<'SUMS'
1afb2eb88f081f7efc2a264a2b8d22f1b7f0b2caf1275e6da06a1a3ac472d4e6  copy.layout
b198ead73141e0b8bcf34e4b2c6cce4e3a22c0d3fc84091e7e276f8a1615c70a  copy.report
eef432bc47d17a3cc4bcbb2d4038a3819a56ce9d5db76f0ec97f8d9432781668  copy.controls
caf3ecbc94aa7ef7b4f3b74f568839ee6b1c97f83d6a174f3be066799add3a50  copy.prove
8400f4bbd710991ce98281dd1a200d1d6ee5c79f49b81b2631623fb60d4c095d  string.layout
e7852240d599a2b982aeaeb970b19a50f22edf09aef09e10eb4894192e1b8c6d  string.report
6e0e2b795358774111ef25306ee90acf5760dc8e3cbbc8c033309565533672d8  string.controls
fad59881f666a1beed419126333908c967b875cd58cc6f0de6c73c7cf7778d53  string.prove
SUMS
echo 'Matched both CRC64 layouts and receipts, four Lean programs and 22 refusals.'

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
