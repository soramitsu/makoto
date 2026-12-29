#!/bin/sh
# Reference operands from the original independent integer decoder.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/reservation_words
else
    bin=$1
fi
check() {
    printf '[%s,%s]\n' "$1" "$(($2))" >"$dir/input"
    test "$("$bin" one "$dir/input")" = "$3"
}
reject() {
    printf '[%s,%s]\n' "$1" "$2" >"$dir/input"
    if "$bin" one "$dir/input" >"$dir/output" 2>"$dir/error"; then
        echo "accepted invalid instruction $2" >&2
        exit 1
    fi
    test ! -s "$dir/output"
    grep -F -- "$3" "$dir/error" >/dev/null
}
check 4096 0xd65f03c0 '["ret",30]'
check 0 0x17ffffff '["b",18446744073709551612]'
check 18446744073709551612 0x94000001 '["bl",0]'
check 4096 0x54ffffe9 '["cond",9,4092]'
check 4096 0xb4000068 '["cbz",8,64,4108]'
check 4096 0x35000021 '["cbnz",1,32,4100]'
check 4096 0xb50000a8 '["cbnz",8,64,4116]'
check 4096 0x3707ffe8 '["tbnz",8,0,4092]'
check 4096 0xa9057bfd '["stp",29,30,31,80,8,"plain"]'
check 4096 0xad0603e0 '["stp",0,0,31,192,16,"plain"]'
check 4096 0xa9bf7bfd '["stp",29,30,31,-16,8,"pre"]'
check 4096 0xa8c17bfd '["ldp",29,30,31,16,8,"post"]'
check 4096 0xf9401e60 '["ldr",0,19,56,8]'
check 4096 0xf9001e61 '["str",1,19,56,8]'
check 4096 0x3cc00001 '["ldr",1,0,0,16]'
check 4096 0x3c9ff0f6 '["str",22,7,-1,16]'
check 4096 0xb85003e0 '["ldr",0,31,-256,4]'
check 4096 0xf84ff3e0 '["ldr",0,31,255,8]'
check 4096 0xf8206801 '["strx",1,0,0]'
check 4096 0x913ffc00 '["addi",0,0,4095]'
check 4096 0xd1000c42 '["subi",2,2,3]'
check 4096 0xf100041f '["cmpi",0,1]'
check 4096 0xb100083f '["cmni",1,2]'
check 4096 0xcb000000 '["sub",0,0,0]'
check 4096 0xab000001 '["adds",1,0,0]'
check 4096 0x9b007c01 '["mul",1,0,0]'
check 4096 0x9bc07c01 '["umulh",1,0,0]'
check 4096 0xeb00001f '["cmp",0,0]'
check 4096 0x9a803000 '["csel",0,0,0,3]'
check 4096 0x9a808003 '["csel",3,0,0,8]'
check 4096 0xaa0103e0 '["mov",0,1]'
check 4096 0x52800011 '["imm",17,0]'
check 4096 0xd2800020 '["imm",0,1]'
check 4096 0xd2ffffe4 '["imm",4,18446462598732840960]'
check 4096 0x92800002 '["imm",2,18446744073709551615]'
check 4096 0x6f00e400 '["zero",0]'
check 4096 0x9e67000c '["fmov",12,0]'
check 4096 0x4e181cce '["ins",14,6]'
reject 1 0 'invalid instruction address'
reject 18446744073709551616 0 'invalid instruction address'
reject 4096 4294967296 'invalid instruction word'
reject 4096 false 'invalid instruction word'
reject 4096 "$((0xa9400000))" 'overlapping pair registers'
reject 4096 "$((0xa9800400))" 'overlapping pair registers'
reject 4096 0 'unsupported reservation instruction 0x00000000 at 0x1000'
# Unreached unsupported words remain diagnostic values until fetched.
printf '[[0,0],[4,%s],[8,%s]]\n' "$((0xd65f03c0))" "$((0xa9400000))" >"$dir/input"
test "$("$bin" table "$dir/input")" = '["unsupported reservation instruction 0x00000000 at 0x0",["ret",30],"overlapping pair registers"]'
echo 'Checked reservation operands, address wrap, overlap and deferred errors.'

# The small synthetic program uses the real 25-word caller prefix (relinked
# BL), a purpose-built scratch routine and two external stubs. Deliberate
# zero words in an unreachable gap check the decoder's deferred diagnostics.
fixture=$here/fixture.json
"$bin" tests "$fixture" >"$dir/tests"
printf '%s\n' 'Uniform and rejected comparisons 230 256' 'Concrete paths 127' >"$dir/want"
cmp "$dir/tests" "$dir/want"
cat >"$dir/cases" <<'JSON'
[[0,0,null],[1,65534,0],[1,65534,4],[1,65534,null],[65535,18446744073709551615,7],[0,1,null],[1,1,8]]
JSON
"$bin" execute "$fixture" "$dir/cases" >"$dir/trace"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
test "$(digest "$dir/trace")" = 04eee37cf30584c4776aadbe4fe99dfc38732afed8cb8c9b05790adc76a10125
# The alternate assembly sample must fail the pinned path totals.
if "$bin" paths "$fixture" >"$dir/output" 2>"$dir/error"; then exit 1; fi
test ! -s "$dir/output"
grep -F 'instruction or stack count' "$dir/error" >/dev/null
printf '[[1,1,-1],[1,1,8],[0,1,null],[0,0,0],[4,3,null]]\n' >"$dir/invalid"
test "$("$bin" execute "$fixture" "$dir/invalid")" = '["failure lane","failure lane","split length at capacity boundaries","failure lane","length bounds"]'

# Reconstruct the complete replay from the seven hash-pinned instruction
# ranges. The Mach-O layout here is modeled, not read from an archive.
binding=$here/binding.json
words=$dir/words
"$bin" bind "$binding" >"$words"
test "$(digest "$words")" = 3479fb295520204b8abb9ae624af63a2699f26bd001a0b9d1074652c189a522f
reject_binding() {
    sed "$1" "$binding" >"$dir/changed"
    if "$bin" bind "$dir/changed" >"$dir/output" 2>"$dir/error"; then exit 1; fi
    test ! -s "$dir/output"
    grep -F "$2" "$dir/error" >/dev/null
}
reject_binding 's/3506734079/3506734078/' 'changed reservation code scratch'
reject_binding 's/4295311616/4294996561/' 'runtime text fixup'
reject_binding 's/"data_in_code": \[\]/"data_in_code": [[3255,3257]]/' 'data in release code'
reject_binding 's/ColumnsEBG_/ColumnsEBH_/' 'wrong Columns destructor'
"$bin" paths "$words" >"$dir/report"
test "$(digest "$dir/report")" = 9ff4cbe5ffbf6401618002f0d504877560530a2ec70a90bf8155e090d47f02c0
"$bin" controls "$words" "$here/changes.json" >"$dir/all-edits"
test "$(digest "$dir/all-edits")" = 6e0e653694f7ca879e368eb59f48cbc230d5c750ed74ce9632f146a935209983
"$bin" tests "$words" >"$dir/interval-tests"
cmp "$dir/interval-tests" "$dir/want"
echo 'Replayed 6,652 steps, 127 singleton paths and all 41 reached edits.'

# Pinned observer bytes reconstructed independently from the Rust probe cases.
"$bin" projection "$words" "$here/allocation.json" >"$dir/counts"
printf '%s\n' '{"failed_reservations":32,"successful_reservations":17,"invalid_width_excluded":3}' >"$dir/want"
cmp "$dir/counts" "$dir/want"
cp "$here/allocation.json" "$dir/wrong"
printf '\n' >>"$dir/wrong"
if "$bin" projection "$words" "$dir/wrong" >"$dir/output" 2>"$dir/error"; then exit 1; fi
test ! -s "$dir/output"
grep -F 'different allocation report' "$dir/error" >/dev/null
echo 'Matched all 19 path reports and 52 observer cases.'

# Compare both complete report forms with the independent encoder.
# The two checked-in JSON fixtures stand in for opaque image bytes.
: >"$dir/empty"
"$bin" replay "$words" "$here/allocation.json" "$binding" "$dir/empty" "$here/changes.json" >"$dir/replay"
test "$(digest "$dir/replay")" = 1c6b3d3778c0e482bb0f88d7ede8922f0fa0fcc93b4771f850c6e0053c34cca3
"$bin" summary "$dir/replay" >"$dir/summary"
grep -Fxq 'Interval paths 19' "$dir/summary"
grep -Fxq 'Rejected edits 41' "$dir/summary"
"$bin" replay "$words" "$here/allocation.json" "$binding" "$fixture" "$dir/empty" >"$dir/replay"
test "$(digest "$dir/replay")" = a8e96d8f3e1764ff66179a19493b76fa4ffd1f458a06f1b2a4f0aedb0c118196
if "$bin" replay "$words" "$dir/wrong" "$binding" "$fixture" "$dir/empty" >"$dir/output" 2>"$dir/error"; then exit 1; fi
test ! -s "$dir/output"
echo 'Matched the single and paired report encodings.'

# Eleven edits also apply to the short assembly sample.
awk '
    BEGIN { print "[" }
    /"bounded",/ || /"scratch", (4|149|150),/ {
        sub(/,$/, "")
        if (count++) print ","
        printf "%s", $0
    }
    END { print "]"; if (count != 11) exit 1 }
' "$here/changes.json" >"$dir/edits"
"$bin" controls "$fixture" "$dir/edits" >"$dir/labels"
test "$(digest "$dir/labels")" = f30ba29bd9a2dbf4e32eeacef10000493c519fe89746d2436e432558bb478e91
sed 's/2835708925/2835708924/' "$dir/edits" >"$dir/bad"
if "$bin" controls "$fixture" "$dir/bad" >"$dir/output" 2>"$dir/error"; then exit 1; fi
grep -F 'stale mutation' "$dir/error" >/dev/null
sed 's/"bounded save"/"wrong rejection"/' "$dir/edits" >"$dir/bad"
if "$bin" controls "$fixture" "$dir/bad" >"$dir/output" 2>"$dir/error"; then exit 1; fi
grep -F 'wrong rejection for' "$dir/error" >/dev/null
echo 'Rejected eleven common edits on the separate assembly sample.'
