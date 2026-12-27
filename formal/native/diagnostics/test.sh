#!/bin/sh
# RET-filled ranges exercise source generation. These synthetic instructions
# do not constitute a machine proof or a release.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/windows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
checker=./target/debug/diagnostics
cp "$here/windows.json" profile
for file in "$here"/templates/*.lean.in; do
    name=$(basename "$file" .lean.in)
    jq -n --arg name "$name" --rawfile body "$file" '{($name):$body}'
done | jq -cs 'add' > templates

# All ranges refer to one common byte buffer. Each row of synthetic
# decisions changes action once, at byte 128.
jq -sc --slurpfile rules profile '
    ($rules[0].fingerprints | map({key:.[0],value:.[1]}) | from_entries) as $hash |
    {functions:(map({key:.[0],value:[.[1],.[2],$hash[.[0]],0,.[3],.[4]]}) | from_entries),
     symbols:{"_memcpy":48256,"_memmove":48268,"_bzero":48220,"_mk_crc64_xz_copy":48640},
     actions:[range(10) | [range(256) | if . < 128 then "done" else "more" end]]}' \
    "$here/tests/layout.jsonl" > observations
i=0
while [ "$i" -lt 512 ]; do
    printf '\300\003\137\326'
    i=$((i+1))
done > code
"$checker" profile observations code templates > actual
jq -e 'length==26 and ([.[].diagnostic_pcs[]]|length)==58 and
    .[-1].fast_region_words==4 and
    .[-1].theorem=="utfEntry33" and
    (.[0].lean|startswith("def scalarBody")) and
    ([.[].lean|contains("@")]|any|not) and
    ([.[].lean|contains("if byte < 128 then .stop else .more")]|any)' actual >/dev/null
refuse() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted a changed binding or published incomplete evidence" >&2
        exit 1
    fi
}
for change in \
    '.functions["frame::write_header"][5][0][0]="unbound"' \
    '.functions["payload::put_prefix"][5][1][1]+=4' \
    '.functions["literal::parse"][4]-=4' \
    '.functions["payload::write_word"][2]="bad"' \
    '.functions["private literal::format"][5]|=reverse' \
    '.functions["simdutf8::utf8_words"][5][0][1]=10840' \
    'del(.functions["payload::get_span"])' \
    'del(.symbols._memcpy)' \
    '.actions[1][2]="invalid"'; do
    jq "$change" observations > changed
    refuse profile changed code templates
done
jq '.word="@unknown@"' templates > bad
refuse profile observations code bad
head -c 52 code > short
refuse profile observations short templates
refuse profile observations code templates extra
echo 'Checked 26 linked proof rows and 12 rejection controls'
