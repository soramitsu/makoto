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

# Reconstruct the same six observations using only checked ordinals,
# byte ranges, linked instruction bytes and the three source templates.
jq -nc '{"payload::get_prefix":0,"payload::put_span":1,
         "payload::get_tagged":2,"payload::read_option":3,"payload::read_result":4,
         "payload::put_tagged":5,"payload::write_option":6,"payload::write_result":7}' > "$temp/ids"
jq -c '. as $img |
    reduce ("get_tagged","read_option","read_result","put_tagged","write_option","write_result") as $n
    ({at:8,rows:[[0,$img.get,0,4],[1,$img.put,4,4]]};
      (($img[$n].code|length)*4) as $size |
      .rows += [[(.rows|length),$img[$n].pc,.at,$size]] | .at += $size) | .rows' \
    "$here/image.json" > "$temp/ranges"
jq -r '0,0,.get_tagged.code[],.read_option.code[],.read_result.code[],
    .put_tagged.code[],.write_option.code[],.write_result.code[]' "$here/image.json" |
    awk '{ n=$1; for(i=0;i<4;i++){printf "%02x",n%256; n=int(n/256)} }' |
    xxd -r -p > "$temp/image"
set -- "$here/../tagged_rows.lean.inc" "$here/control.lean.inc" "$here/fixtures/alternate.lean.inc"
"$bin" linked-tagged "$temp/ids" "$temp/ranges" "$temp/image" "$@" > "$temp/linked"
cmp "$temp/result" "$temp/linked"
for edit in '.[0][1]+=4' '.[1][1]+=4' '.+.' '.[-1][3]-=1'; do
    jq -c "$edit" "$temp/ranges" > "$temp/bad"
    reject linked-tagged "$temp/ids" "$temp/bad" "$temp/image" "$@"
done
jq -c '. as $doc | {fns:[("read_option","write_option") as $n |
       {name:{module:"payload",name:$n},ensures:$doc[$n]}]}' "$here/clauses.json" > "$temp/core"
"$bin" change-tagged "$temp/core" > "$temp/changed-core"
jq -c '.fns[0].ensures' "$temp/changed-core" > "$temp/edited-reader"
jq -c '.fns[1].ensures' "$temp/changed-core" > "$temp/edited-writer"
for edit in '.fns+=.fns' '.fns[1].name.module="elsewhere"'; do
    jq -c "$edit" "$temp/core" > "$temp/bad"
    reject change-tagged "$temp/bad"
done
echo 'Matched linked tagged rows and rejected displaced targets and ambiguous names'

for name in read_option write_option; do
    case "$name" in
        read_option) mode=reader; expected=557e04d237262039c89e65955a546ab15e43a02b206821ba10d42ff0205240d7 ;;
        write_option) mode=writer; expected=b6dad9e5707773449e372d7755a95d373cb316ba21da276cfc628512eb3e9ce1 ;;
    esac
    jq -c --arg name "$name" '.[$name]' "$here/clauses.json" > "$temp/clause"
    "$bin" "$mode" "$temp/clause" > "$temp/changed"
    test "$(digest < "$temp/changed")" = "$expected"
    jq -cj . "$temp/edited-$mode" > "$temp/actual"
    cmp "$temp/actual" "$temp/changed"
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


# Select the same functions through a retained-ABI table. The object in
# this fixture is a placeholder for testing the receipt protocol.
echo '{"payload::get_prefix":1,"payload::put_span":2,"simdutf8::valid_utf8":3,"payload::read_string":4,"payload::write_string":5}' >"$temp/ids"
jq '[[1,.targets.get,0,4],[2,.targets.put,4,4],[3,.targets.utf,8,4],
     [4,.read_string.pc,12,184],[5,.write_string.pc,196,120]]' "$temp/strings" >"$temp/ranges"
jq -r '(0,0,0,.read_string.code[],.write_string.code[])' "$temp/strings" |
    awk '{ n=$1; for (i=0;i<4;i++) {printf "%02x", n%256; n=int(n/256)} }' |
    xxd -r -p >"$temp/image"
printf '{}' >"$temp/core"
jq -n --arg binary "$(digest <"$temp/image")" --arg core "$(digest <"$temp/core")" \
    '{image_sha256:$binary,signed:{checked_core_sha256:$core},
      theorem:"Norito.Release.Utf8Complete.validator",proof_directory:"proofs-test"}' >"$temp/public"
test "$("$bin" caller-dir "$temp/public")" = proofs-test
jq '.proof_directory="proofs-test/.."' "$temp/public" >"$temp/changed"
reject caller-dir "$temp/changed"
set -- "$temp/ids" "$temp/ranges" "$temp/image" "$here/../utf8_callers.lean.inc" "$here/string_edits.json"
"$bin" linked-utf8 "$@" >"$temp/linked"
cmp "$temp/callers" "$temp/linked"
reject caller-source "$@" "$temp/public" "$temp/changed" "$temp/core"
set -- "$@" "$temp/public" "$temp/public" "$temp/core"
"$bin" caller-source "$@" >"$temp/checked"
cmp "$temp/linked" "$temp/checked"
printf object >"$temp/object"
set -- "$@" "$temp/Utf8Callers" "$temp/object" "$temp/proofs-test" proofs-output
"$bin" caller-result "$@" >"$temp/report"
jq -e --arg hash "$(digest <"$temp/Utf8Callers")" --arg object "$(digest <"$temp/object")" \
   '.proof_sha256==$hash and .proof_object_sha256==$object and .proof_directory=="proofs-output"
    and (.theorems|length)==2 and (.rejected_mutations|length)==11' "$temp/report" >/dev/null
cp "$temp/Utf8Callers" "$temp/saved"
echo changed >>"$temp/Utf8Callers"
reject caller-result "$@"
mv "$temp/saved" "$temp/Utf8Callers"
echo changed >>"$temp/core"
reject caller-result "$@"
echo 'Checked the linked caller selection, validator identities and compiled source receipt'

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
