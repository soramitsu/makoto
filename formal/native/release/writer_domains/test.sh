#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/writer_domains
else
    bin=$1
fi
model=$here/../forward_domains.lean.inc
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
reject() {
    if "$bin" prove "$1" "$2" "$model" > "$temp/out" 2> "$temp/error" || [ -s "$temp/out" ]; then
        echo 'Unexpected writer call acceptance' >&2
        exit 1
    fi
    grep -Fxq 'invalid linked writer domain' "$temp/error"
}
"$bin" plan > "$temp/plan"
test "$(digest "$temp/plan")" = e0f783c833a4228953ad54c7f06f3d03205a51ed7881a024222f9eeb2c06d261
xxd -r -p "$here/fixture.hex" > "$temp/body"
"$bin" prove "$here/fixture.json" "$temp/body" "$model" > "$temp/original"
test "$(digest "$temp/original")" = e0d2ce38f98412838a11c8a170586e8f342d77e5f0ec2e5180a8788fb6d88610
test "$("$bin" loans "$here/fixture.json")" = 18

# Feed the archived observations through the same separated channels
# used by the independent caller interpreter. Unselected targets need
# only addresses, their instruction bodies are never observed here.
jq '. as $f |
    [range(0;.routines|length) as $i | .routines[$i] as $row |
      (if $i==0 then 0 else .routines[$i-1][2] end) as $offset |
      [$row[0],$row[1],$offset,($row[2]-$offset)]] +
    [.targets[] | [.[1],.[0],0,4]] + [["payload::get_prefix",42336,0,4]]' \
    "$here/fixture.json" > "$temp/entries"
jq '{fns:map((.[0]|split("::")) as $n | {name:{module:$n[0],name:$n[1]}})}' \
    "$temp/entries" > "$temp/core"
jq 'to_entries|map([.key]+.value[1:])' "$temp/entries" > "$temp/ranges"
"$bin" requests "$temp/body" "$temp/core" "$temp/ranges" > "$temp/tasks"
jq -e --slurpfile plan "$temp/plan" '(.tasks|map([.module,.name,.axes]))==$plan[0] and
    .tasks[0].target.put==36260 and .tasks[0].target.get==42336 and .tasks[8].target==34392' \
    "$temp/tasks" >/dev/null
jq '.text_bytes' "$here/fixture.json" > "$temp/width"
jq --slurpfile facts "$here/fixture.json" '[.tasks[] | (.module+"::"+.name) as $caller |
    [[$facts[0].observed[]|select(.[0]==$caller)],[range(0;.code|length)],true]]' \
    "$temp/tasks" > "$temp/executions"
"$bin" linked "$temp/tasks" "$temp/executions" "$temp/width" "$model" > "$temp/from-traces"
cmp "$temp/original" "$temp/from-traces"
"$bin" archive "$temp/body" "$temp/core" "$temp/from-traces" > "$temp/saved"
"$bin" archive "$temp/body" "$temp/core" "$temp/from-traces" "$temp/saved" > "$temp/replayed"
cmp "$temp/saved" "$temp/replayed"
for edit in '.[0][2]=false' '.[0][1]|=.[1:]' '.[0][0]=[]' '.[0]=.[1]' '.[1:]'; do
    jq "$edit" "$temp/executions" > "$temp/changed"
    if "$bin" linked "$temp/tasks" "$temp/changed" "$temp/width" "$model" > "$temp/out" 2>/dev/null ||
        [ -s "$temp/out" ]; then exit 1; fi
done
jq '.sites[0].pc+=4' "$temp/saved" > "$temp/stale"
if "$bin" archive "$temp/body" "$temp/core" "$temp/from-traces" "$temp/stale" > "$temp/out" 2>/dev/null ||
    [ -s "$temp/out" ]; then exit 1; fi
echo 'Matched the 16 linked jobs and archive replay. Rejected five changed traces and a stale transfer.'

# Descriptor origin and contents, stack alignment, cursor guards, transfer
# completeness and object forwarding are all checked before writing proofs.
for change in '.observed[0][3]=0' '.observed[0][3]=56' '.observed[0][4][0]="srcDesc"' \
              '.observed[0][4][1]=17' '.observed[0][4][1]=56' '.observed[0][4][2]=null' \
              '.observed[0][4]=["desc",8,"desc"]' '.observed[0][7][1]=8' \
              '.observed[0][6]=2' '.observed[0][10]=["span"]' '.observed[0][3]+=16' \
              '.observed[6][5]=1' '.observed[6][6]="length"' \
              '.observed[12][5]="pos"' '.observed[12][9]=0' \
              '.observed[21][7][1]=8' '.observed[21][6]=1' '.observed[21][5]="afterTag"' \
              '.observed[24][6]="high"' '.observed[24][7]="low"' \
              '.observed[30][5][2]="desc"' '.observed |= map(select(.[0]!="encoder::seal"))' \
              '.routines[0][3]-=1'; do
    jq -c "$change" "$here/fixture.json" > "$temp/edit"
    reject "$temp/edit" "$temp/body"
done

# Hold the pre-call observations fixed and edit every word in the linked
# code once. The expected digest includes every accepted Lean projection.
xxd -p -c4 "$temp/body" > "$temp/words"
i=0
while [ "$i" -lt 663 ]; do
    awk -v line="$((i+1))" '
        NR==line {
            digit=index("0123456789abcdef",substr($0,2,1))
            $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
        }
        { print }
    ' "$temp/words" | xxd -r -p > "$temp/edit"
    if "$bin" prove "$here/fixture.json" "$temp/edit" "$model" > "$temp/out" 2> "$temp/error"; then
        cat "$temp/out"
        echo
    else
        test "$?" = 1
        test ! -s "$temp/out"
        grep -Fxq 'invalid linked writer domain' "$temp/error"
        echo reject
    fi
    i=$((i+1))
done > "$temp/projections"
test "$(digest "$temp/projections")" = 7399686406095ed6d051fd40ca08ed47e10256f4dc420a47ad3b2ef2513d28c1
echo 'Matched 18 writer calls, 23 failed checks and 663 changed words'

if [ "${WRITER_DOMAIN_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    jq -jr '.[1]' original > ForwardDomains.lean
    lean -j1 -DwarningAsError=true -o ForwardDomains.olean ForwardDomains.lean
    LEAN_PATH="$temp" leanchecker ForwardDomains
    # A B and BL with the same displacement have the same direct target,
    # but the generated goal requires a link-register write.
    printf '\024' | dd of=body bs=1 seek=67 conv=notrunc 2>/dev/null
    "$bin" prove "$here/fixture.json" body "$model" > changed
    jq -jr '.[1]' changed > Changed.lean
    if lean -j1 -DwarningAsError=true Changed.lean > changed.log 2>&1; then exit 1; fi
    grep -q 'error:' changed.log
    echo 'Lean accepted the original writer domains and rejected the changed call opcode'
fi
