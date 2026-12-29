#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    exe=$tmp/target/debug/evidence_bundle
else
    exe=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    if "$exe" "$@" >unexpected 2>error || [ -s unexpected ]; then
        echo "unexpected output from $*" >&2
        exit 1
    fi
    grep -q 'invalid A2 operation' error
}
for op in produce replay; do
    test "$("$exe" mode "$op" scalar)" = "$op"
    for family in guards widths loops padding tails spans span-transfer crc-step; do
        test "$("$exe" mode "$op" "$family")" = "$op-$family"
    done
done
reject mode produce unknown
reject mode replay span_transfer
reject mode replay scalar more
reject mode verify tails
hash() { shasum -a 256 | cut -d' ' -f1; }
printf '%s' image >image
printf '%s' core >core
printf '%s' ofuda >ofuda
i=$(hash <image)
c=$(hash <core)
s=$( { printf 'makoto.ofuda.v1\000'; cat ofuda; } | hash)
printf '{"image_sha256":"%s","core_sha256":"%s","source_certificate":"sha256:%s",' "$i" "$c" "$s" >prefix.json
packet() { cat prefix.json; printf ' "evidence":%s}\n' "$1"; }
packet '{"z":"second","\u0061":"first","λ":"third"}' >bundle
"$exe" summary bundle image core ofuda >report
printf '{"image_sha256":"%s","core_sha256":"%s","source_certificate":"sha256:%s","entries":["a","z","λ"],"bundle_sha256":"%s"}' \
    "$i" "$c" "$s" "$(hash <bundle)" >expected
cmp expected report
reject summary bundle core core ofuda
reject summary bundle image image ofuda
reject summary bundle image core image
reject summary bundle image core ofuda extra
for edits in '{}' '[]' '{"a":1}' '{"a":"one","\u0061":"two"}' '{"":"one"}'; do
    packet "$edits" >edited
    reject summary edited image core ofuda
done
h=$( { printf 'makoto.core.v1\000'; cat core; } | hash)
printf '{"core":"sha256:%s","package":{"name":"norito","kind":"lib"},"capabilities":{"granted":[],"reachable":[],"used":[]},"assumptions":[],"summary":{"proved":99,"total":99}}' "$h" >cert
printf 'core\n' >with_lf
printf 'core\n\n' >extra
for file in core with_lf; do
    "$exe" source "$file" cert >result
    cmp core result
done
reject source extra cert
reject source image cert
for edit in 's/norito/another/' 's/"lib"/"bin"/' 's/"total":99/"total":98/' \
            's/"used":\[\]/"used":["io"]/' 's/"assumptions":\[\]/"assumptions":[1]/'; do
    sed "$edit" cert >edited
    reject source core edited
done
test "$("$exe" message report)" = "Accepted 3 native A2 objects for sha256:$s"
reject message bundle
echo 'Checked source binding, the capability gate, LF handling and the acceptance line.'
echo 'Checked 18 Saniwa modes, three input identities, sorted entry names and exact bundle bytes.'
