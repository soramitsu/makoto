#!/bin/sh
# Compare edits separately from attempts to prove the original routines.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
check=$tmp/target/debug/controls
words=$here/word_cases.json
fixtures=$here/word_fixtures.json
cd "$tmp"
reject() {
    if "$check" word-report "$words" bad > partial 2>error || [ -s partial ]; then
        echo 'Invalid observation passed' >&2
        exit 1
    fi
}
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }

for group in $(jq -r 'keys[]' "$words"); do
    jq --arg group "$group" '{group:$group,results:(.[$group]|to_entries|map({index:.key,error:"rejected"}))}
         | if .group=="length_write" then .results[-1].error="omega could not prove"
           elif (.group|startswith("crc16")) then .results[-1].error="transition"
           else . end' "$words" > results
    "$check" word-report "$words" results > report
    jq -r --arg group "$group" '.[$group][] | "Rejected " + .label' "$words" > expected
    cmp expected report
    for edit in '.results[0].error=null' 'del(.results[-1])' '.results |= reverse' '.results += [.results[0]]'; do
        jq "$edit" results > bad
        reject
    done
    case "$group" in
        length_write|crc16*)
            jq '.results[-1].error="unrelated failure"' results > bad
            reject ;;
    esac
done
echo 'Checked eight rejection reports, order, counts and failure reasons.'


# The linked driver derives its file offsets, labels and control windows
# from the image index and Core ranges. Keep the virtual addresses
# different from the file offsets in this fixture.
cat >index <<'JSON'
{"text":0,"sections":[[0,0,4096,64,128,1]],"segments":[[0,3968,2048,0,2048]]}
JSON
echo '[[1,4128,160,32],[0,4096,128,32]]' > ranges
echo '{"fns":[{"name":{"module":"literal","name":"checksum"}},{"name":{"module":"literal","name":"prefix_crc"}}]}' > core
jq -nc '[[4480,("00"*512)]]' > constants
"$check" context index ranges core crc16 constants > linked
jq -e '.text==[128,4096,64] and .entries["literal::prefix_crc"]==[1,4128,32] and
       .entries._mk_ccitt_table==[2,4480,512] and .table==[512,4480,512]' linked >/dev/null
jq -nc '{seal_frame:[[4128,1]],write_frame:[],open_frame:[],crc64_xz:[],
         checksum_and_alignment:[],rejects_malformed_frames:[]}' > calls
"$check" context index ranges core checksum calls > linked
jq -e '.transfers["frame::seal_frame"]==[[4128,1]]' linked >/dev/null
for edit in '.[0][0]=2' '.[0]|=.[0:2]'; do
    jq "$edit" ranges > bad
    if "$check" context index bad core checksum calls > partial 2>error || [ -s partial ]; then exit 1; fi
done
for edit in '.[0][0]=3952' '.[0][0]=5508' '.[0][1]="00"'; do
    jq "$edit" constants > bad
    if "$check" context index ranges core crc16 bad > partial 2>error || [ -s partial ]; then exit 1; fi
done
# Both the historical symbol and retained Core paths must regenerate
# exactly the same Lean source as the standalone word decoder.
xxd -r -p "$here/../crc_rank/wrapper.hex" > wrapper
echo '[19676,41784]' > addresses
"$check" crc wrapper addresses > direct
echo '[[41784,"c0035fd6"]]' > target.json
hex=$(xxd -p wrapper | tr -d '\n')
jq -nc --arg body "$hex" '[[19676,$body]]' > symbol
"$check" linked-crc symbol target.json > via-symbol
cmp direct via-symbol
od -An -tu1 -v wrapper > bytes
jq -s '[range(0;length;4) as $i |
    .[$i]+256*.[($i+1)]+65536*.[($i+2)]+16777216*.[($i+3)]] as $code |
    {entries:{"frame::crc64_xz":{base:19676,code:$code}}}' bytes > selected
"$check" linked-crc selected target.json > via-core
cmp direct via-core
echo 'Matched both CRC wrapper inputs and rejected five malformed control inventories.'

for input in "$@"; do
    # Resolve relative paths against the invoking directory.
    case $input in /*) ;; *) input=$OLDPWD/$input;; esac
    pin=$(digest "$input")
    jq -e --arg pin "$pin" '.[$pin]' "$fixtures" > fixture
    size=$(wc -c < "$input")
    for group in $(jq -r '.digests | keys[]' fixture); do
        jq -r --arg group "$group" '.[$group] | to_entries[] | "\(.key) \(.value.label)"' "$words" > labels
        : > hashes
        while read -r index label; do
            jq --arg group "$group" --argjson index "$index" '.facts + {$group,$index}' fixture > request
            "$check" edit "$words" request "$input" > packet
            head -n 1 packet | jq -e --argjson i "$index" '.index == $i and .before != .after' >/dev/null
            tail -c "$size" packet > mutant
            printf '%s %s\n' "$(digest mutant)" "$label" >> hashes
        done < labels
        [ "$(digest hashes)" = "$(jq -r --arg group "$group" '.digests[$group]' fixture)" ]
        echo "Matched all $group image edits."
    done
done
