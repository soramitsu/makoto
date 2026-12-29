#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/tagged_paths
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

# Compare every returned ABI row, machine hash, instruction count, and
# discovered mutation site with the previous independent implementation.
"$bin" audit "$here/image.json" > "$temp/audit"
test "$(jq -Scj . "$temp/audit" | digest)" = 310283d2b3bdc90dac9fc65aa455d223d58fbe9b28a0c1ba0761281f723be152
jq -c --rawfile template "$here/../tagged_rows.lean.inc" \
    --rawfile control "$here/control.lean.inc" --rawfile alternate "$here/fixtures/alternate.lean.inc" \
    '.+{template:$template,control:$control,alternate:$alternate}' "$here/image.json" > "$temp/input"
"$bin" rows "$temp/input" > "$temp/result"
jq -jr '.[0]' "$temp/result" > "$temp/TaggedRows.lean"
test "$(digest < "$temp/TaggedRows.lean")" = ac1f1399d0fbbd294c678d1bbe209662c5d37f4dea259c379c19c312170ad1f3
test "$(jq -jr '.[1]' "$temp/result" | digest)" = 8f3a26a2fec961247e13074efc9e8ee11a44c3d7ce469d4c501dc934737af64d
jq -ce --slurpfile audit "$temp/audit" '.[2:4] == $audit[0][2:4]' "$temp/result" >/dev/null

for name in read_option write_option; do
    case "$name" in
        read_option) mode=reader; expected=557e04d237262039c89e65955a546ab15e43a02b206821ba10d42ff0205240d7 ;;
        write_option) mode=writer; expected=b6dad9e5707773449e372d7755a95d373cb316ba21da276cfc628512eb3e9ce1 ;;
    esac
    jq -c --arg name "$name" '.[$name]' "$here/clauses.json" > "$temp/clause"
    "$bin" "$mode" "$temp/clause" > "$temp/changed"
    test "$(digest < "$temp/changed")" = "$expected"
    reject "$mode" "$temp/changed"
    jq -c '.[0].prop.kind.Match[1][0].body |= [.,.]' "$temp/clause" > "$temp/duplicate"
    reject "$mode" "$temp/duplicate"
done
for edit in '.get+=4' '.put+=4' '.read_option.pc+=1' '.write_option.code+=[0]' \
            '.get_tagged.code[11]+=65536' '.put_tagged.code[24]+=1' \
            '.template=""' '.control=""' '.alternate=""'; do
    jq -c "$edit" "$temp/input" > "$temp/bad"
    reject rows "$temp/bad"
done
reject reader "$temp/no-file"
reject audit "$here/image.json" extra
echo 'Matched 48 reader and 16 writer rows, 12 code edits and two source edits'

# Independently flip one bit in each instruction. The accepted edits
# change registers in ways that preserve the results on all cases.
jq -c '{get_tagged:[],read_option:[57,58,59,60,63,66],read_result:[56,57,58,60,70,73,75],
       put_tagged:[34,35],write_option:[],write_result:[34,35]} as $ok |
    ($ok|keys[]) as $name | range(.[$name].code|length) as $i |
    [($ok[$name]|index($i)!=null),(.[$name].code[$i]|=if .%2==0 then .+1 else .-1 end)]' \
    "$here/image.json" > "$temp/edits"
while IFS= read -r edit; do
    printf '%s\n' "$edit" | jq -c '.[1]' > "$temp/other"
    case "$edit" in
        "[true,"*)
            "$bin" audit "$temp/other" > "$temp/actual"
            jq -ce --slurpfile audit "$temp/audit" '.[0:2] == $audit[0][0:2]' "$temp/actual" >/dev/null ;;
        *) reject audit "$temp/other" ;;
    esac
done < "$temp/edits"
echo 'Matched 382 single-bit edits across six linked routines'

jq -c --rawfile template "$here/../utf8_callers.lean.inc" \
    --slurpfile edits "$here/string_edits.json" '.+{template:$template,edits:$edits[0]}' \
    "$here/strings.json" > "$temp/strings"
"$bin" audit-utf8 "$temp/strings" > "$temp/observed"
test "$(jq -Scj . "$temp/observed" | digest)" = 8186ef1aeb7d35064c1d1310ca18068c6258cc40d2b20e15ad5e3899dd6fb733
"$bin" utf8 "$temp/strings" > "$temp/callers"
jq -jr '.[0]' "$temp/callers" > "$temp/Utf8Callers"
test "$(digest < "$temp/Utf8Callers")" = fa2195639a6f2c02c508c9b7ae2ade5946b9ed6f2478005033abd4323a7df33d
jq -ce --slurpfile audit "$temp/observed" '.[1] == $audit[0][1]' "$temp/callers" >/dev/null
for change in '.targets.get+=4' '.targets.utf+=4' '.targets.put+=4' '.template=""' \
              '.edits.read_string[0]=.edits.read_string[1]' '.edits.write_string[0][1]=0'; do
    jq -c "$change" "$temp/strings" > "$temp/bad"
    reject utf8 "$temp/bad"
done
# After validation has failed X0 already contains zero. Changing MOV X0,#0
# to MOV X1,#0 therefore preserves the writer's two zero result words.
jq -c '("read_string","write_string") as $name | range(.[$name].code|length) as $i |
    [($name=="write_string" and $i==25),(.[$name].code[$i]|=if .%2==0 then .+1 else .-1 end)]' \
    "$temp/strings" > "$temp/edits"
while IFS= read -r edit; do
    printf '%s\n' "$edit" | jq -c '.[1]' > "$temp/other"
    case "$edit" in
        "[true,"*)
            "$bin" audit-utf8 "$temp/other" > "$temp/actual"
            jq -ce --slurpfile audit "$temp/observed" '.[0] == $audit[0][0]' "$temp/actual" >/dev/null ;;
        *) reject audit-utf8 "$temp/other" ;;
    esac
done < "$temp/edits"
echo 'Matched 48 UTF-8 caller rows, 11 machine controls and 76 single-bit edits'

if [ "${TAGGED_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    lean -j1 -o TaggedRows.olean TaggedRows.lean
    {
        echo 'import Lean'
        echo 'abbrev W := BitVec 64'
        sed -n '/^def readerRows /,/^private theorem exactly /{ /^private theorem exactly /!p; }' Utf8Callers
    } > Callers.lean
    lean -j1 -o Callers.olean Callers.lean
    echo 'Lean checked the tagged and UTF-8 caller rows'
fi
