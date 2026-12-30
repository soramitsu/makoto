# Exercise a successful scalar body, an unsupported body, and a successful
# empty inventory separately. These synthetic packets do not supply proofs.
cat > "$tmp/app" <<'JSON'
{"package":"app","entry":0,"fns":[{"name":{"module":"main","name":"a"},"body":[]},
{"name":{"module":"main","name":"b"},"body":[]}]}
JSON
tag=$({ printf 'makoto.core.v1\000'; cat "$tmp/app"; } | shasum -a 256 | cut -d ' ' -f 1)
cat > "$tmp/claims" <<JSON
{"name":"app","entry":0,"core":"sha256:$tag","bodies":[{"id":0,"name":"main::a"},{"id":1,"name":"main::b"}],
 "goals":[{"item":"main::a","kind":"function","id":"main::a#s0.assert.1","text":"#s0.assert.1 [] [] t"},
          {"item":"main::a","kind":"function","id":"main::a#s1.assert.1","text":"#s1.assert.1 [] [] t"}]}
JSON
jq '{name,entry,bodies} | .bodies[0].goals=["#s0.assert.1 [] [] t","#s1.assert.1 [] [] t"] |
    .bodies[1].goals=null' "$tmp/claims" > "$tmp/observed"
set -- "$driver" scalar app "$tmp/app" "$tmp/claims"
"$@" "$tmp/observed" > "$tmp/result"
jq -e '.accepted==["main::a"]' "$tmp/result" > /dev/null
jq '.bodies[1].goals=[]' "$tmp/observed" > "$tmp/changed"
"$@" "$tmp/changed" > "$tmp/result"
jq -e '.accepted==["main::a","main::b"] and .matched==["main::a#s0.assert.1","main::a#s1.assert.1"]' \
    "$tmp/result" > /dev/null
for edit in '.bodies[0].goals=[]' '.bodies[0].goals|= .[:1]' '.bodies[0].goals|= reverse' \
    '.bodies[0].goals|= .+.' '.bodies|=reverse' '.entry=1'; do
    jq "$edit" "$tmp/observed" > "$tmp/changed"
    reject "$@" "$tmp/changed"
done
for edit in '.goals[0].id="main::a#s2.assert.1"' '.bodies[0].extra=true' '.goals[0].item="main::c"'; do
    jq "$edit" "$tmp/claims" > "$tmp/changed"
    reject "$driver" scalar app "$tmp/app" "$tmp/changed" "$tmp/observed"
done
{ cat "$tmp/app"; printf ' '; } > "$tmp/changed"
reject "$driver" scalar app "$tmp/changed" "$tmp/claims" "$tmp/observed"

# Constructor observations must carry the exact three goals and verdict.
jq '.goals=[range(0;3) | ("#loc"+tostring) as $k | {item:"main::a",kind:"function",
    id:("main::a"+$k), text:($k+" [] [] t"), class:(if .==2 then "postcondition" else "refinement" end)}]' \
    "$tmp/claims" > "$tmp/constructor"
jq '(.goals|map(.text)) as $questions | {name,entry,bodies} |
    .bodies[0] += {valid:true,goals:$questions} | .bodies[1] += {valid:null,goals:null}' \
    "$tmp/constructor" > "$tmp/verdict"
set -- "$driver" constructor app "$tmp/app" "$tmp/constructor"
"$@" "$tmp/verdict" > "$tmp/result"
jq -e '.matched == ["main::a#loc0","main::a#loc1","main::a#loc2"]' "$tmp/result" > /dev/null
for edit in '.bodies[0].valid=false' '.bodies[1].valid=true' '.bodies[0].goals|=reverse'; do
    jq "$edit" "$tmp/verdict" > "$tmp/changed"
    reject "$@" "$tmp/changed"
done
for edit in '.goals[0].class="postcondition"' '.goals[2]=.goals[0]' '.goals[2].id="other"'; do
    jq "$edit" "$tmp/constructor" > "$tmp/changed"
    reject "$driver" constructor app "$tmp/app" "$tmp/changed" "$tmp/verdict"
done
printf '%s\n' '{"bodies":[{"name":"echo::empty_stats","valid":false,"goals":[1,2,3]}]}' > "$tmp/false"
printf '%s\n' '{"bodies":[{"name":"echo::empty_stats","valid":null,"goals":null}]}' > "$tmp/absent"
for label in order post; do
    "$driver" changed "$label" "$tmp/false"
    reject "$driver" changed "$label" "$tmp/absent"
done
for label in predicate clause width; do
    "$driver" changed "$label" "$tmp/absent"
    reject "$driver" changed "$label" "$tmp/false"
done
echo 'Checked scalar successes, refusals, goal order, Core identity and constructor verdicts.'

# Independent export digests, including the release patch to SHA-2.
mkdir -p "$tmp/record/inputs"
cat > "$tmp/record/report.json" <<'JSON'
{"suite":"archive","libraries":{
 "sha2":"dc03b016e05ed51515555049a137bd9a22ce68586b74d5f6528be0acc4a7d1ed",
 "norito":"029a3a919dd2a6b7ca911e5b3e2695742f7dba223c61a8c458ca5010df91d89e",
 "simdutf8":"bd0e926002665446525971cd77b51e6b48516f17c885914d0efc6bf6a82f5a1f"}}
JSON
(
    . "$here/corpus.sh"
    here=$PWD
    archive_dir=$tmp/record/inputs
    die() { echo "$*" >&2; exit 1; }
    archive_pins
    for table in export-sources sources; do
        LC_ALL=C awk '{sub(/\r$/, ""); printf "%s\r\n", $0}' \
            "$here/../../../../libraries/$table.toml" > "$tmp/$table.crlf"
    done
    LC_ALL=C awk -f service/pins.awk "$tmp/export-sources.crlf" "$tmp/sources.crlf" > "$tmp/windows-pins"
    cmp "$tmp/pins" "$tmp/windows-pins"
    printf '[libraries.bad]\r\r\n' >> "$tmp/sources.crlf"
    if LC_ALL=C awk -f service/pins.awk "$tmp/export-sources.crlf" "$tmp/sources.crlf" \
            > "$tmp/invalid" 2> "$tmp/error"; then
        die 'Accepted an extra carriage return in a library pin table'
    fi
    grep -q 'invalid library pin table' "$tmp/error"
)
for edit in '.suite="libraries"' '.libraries.sha2="changed"' 'del(.libraries.simdutf8)' \
            '.libraries.extra="unknown"'; do
    jq "$edit" "$tmp/record/report.json" > "$tmp/changed"
    reject "$driver" archive "$tmp/changed" "$tmp/libraries"
done
if sh ./service.sh stats_constructor --work "$tmp/duplicate" --inputs "$tmp" --checked "$tmp" \
    --names echo echo > "$tmp/log" 2>&1; then
    echo 'Duplicate constructor package accepted' >&2
    exit 1
fi
grep -q 'duplicate package name' "$tmp/log"
echo 'Checked library and patch digests and rejected changed archive pins and repeated inputs.'
