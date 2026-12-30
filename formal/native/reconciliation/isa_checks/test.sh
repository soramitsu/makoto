#!/bin/sh
# Replay recorded external ARM observations without any optional solvers.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$dir/isa_checks"
    sh "$here/../../selfhost.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
"$bin" changes >changes.json
test "$(digest changes.json)" = 928114b506db9a16ad23b4b22f57d59bfb8a1a2b9b1154ee2433da6f5800face

check() {
    suite=$1
    if [ "$suite" = relocated ]; then
        "$bin" requests "$suite" "$here/summary.json" >requests.json
    else
        "$bin" requests "$suite" >requests.json
    fi
    test "$(digest requests.json)" = "$3"
    "$bin" check "$suite" "$here/$suite.json" >out
    test "$(cat out)" = "{\"suite\":\"$suite\",\"observations\":$2}"
    sed "$4" "$here/$suite.json" | tr -d '\n' >altered
    if cmp -s altered "$here/$suite.json"; then exit 1; fi
    if "$bin" check "$suite" altered >out 2>error; then exit 1; fi
    test ! -s out
    grep -Fxq 'unexpected ARM64 observation' error
}
check steps 78 16b4cebea43e116422e36b4a758d65625440f3a76732d1012680007fd20c235f \
    's/trial 3: pc mismatch/trial 4: pc mismatch/'
check safety 38 bc7dee462deb93f8c2504c105fcb265b64e4036072ae2d691ed63fcbda1a955c \
    's/313218680/313218681/'
check architecture 14 bb40f509e2ed91877312ceda49a612bacd069b9ef0f49b3a10890525794daa49 \
    's/"stores":2/"stores":1/'
check external 57 d501cca9e9a5dfa0e55addd3666c444fa169faf8711a2f47219e8a0bb0fa5437 \
    's/^\[1,1,/[1,0,/'
check relocated 23 3875626ffaabda6d1c432a7a9984539b09ff7e86a7b2c70c7b70535a228cf28c \
    's/"0x214c8"/"0x214cc"/'
printf '[]' >short
if "$bin" requests relocated short >out 2>error; then exit 1; fi
test ! -s out
echo 'Checked 210 ARM64 observations and 13 instruction edits.'

# Parse the real SMT-LIB in the live safety comparison. The offline
# fixture also exercises failed, missing, vacuous and unknown verdicts.
refuse() {
    status=0
    "$bin" "$@" >partial 2>err || status=$?
    test "$status" = 1
    test ! -s partial
}
"$bin" span-queries >spans
test "$(digest spans)" = f6e38bf4cea05c884014f3fac3a0bfb67e62770f96639ba90980746e3baa0895
observations=$here/fixtures/access.json
jq '.[2]' "$observations" >verdicts
"$bin" span-result verdicts >names
jq -c . names >formatted
jq -c '.[-1]' "$here/safety.json" | cmp - formatted
for edit in 'del(.[1])' '.[4][0]="unsat"' '.[0][0]="unknown"' '.[6][1]="sat"' '.[7][1]="unknown"'; do
    jq "$edit" verdicts >bad
    refuse span-result bad
done

gzip -dc "$here/fixtures/bodies.gz" >combined
head -c 3956 combined >"batch"
tail -c 1432 combined | head -c 308 >adapter
tail -c 1124 combined >closure
"$bin" access-edits batch adapter closure >changes.json
test "$(digest changes.json)" = 35f181a8a3abf141fc95d3d769e81a9658a1c2bb6ff9a8d4e366225f5027a059
jq -r '.[] | "\(.[0]) \(.[1])"' changes.json >sites
while read -r body pc; do
    cp "$body" save
    printf '\000\000\000\000' | dd of="$body" bs=1 seek=$((pc*4)) conv=notrunc 2>/dev/null
    refuse access-edits batch adapter closure
    mv save "$body"
done <sites
"$bin" access-report batch "$observations" >observed
test "$(digest observed)" = f62badbcd472b7f9514cf7afb31bb897e33ab7ad3469a6af3e12e8dcf3ef3ac4
jq '.[0:5]' "$observations" >plain
"$bin" access-report batch plain >observed
test "$(digest observed)" = 23584a7aeb434563adaeeaa5a34afbc7a38e274e948454b4179b46b819c3952d
for edit in '.[5][0]=null' '.[5][14]="other"' '.[5][4]+=" unknown"' 'del(.[5][1])' \
            '.[3].words=988' '.[4].words=357' '.[2][5][1]="sat"'; do
    jq "$edit" "$observations" >bad
    refuse access-report batch bad
done
echo 'Checked eight span verdicts, seventeen edit sites and both access report modes.'

# The programs that read the linked image refuse any other file before
# they start a solver. The modeled bodies are not that image.
other() {
    name=$1
    shift
    status=0
    PATH_CONTROLS=false sh "$here/$name.sh" sh "$dir" "$@" >partial 2>err || status=$?
    test "$status" = 1
    test ! -s partial
    grep -Fxq 'unrecognized chain image' err
}
mkdir proof
other access combined
other layout combined combined
other handler combined
other paths combined proof
other paths combined made --cadical sh
other regions "$dir" combined combined proof
other regions "$dir" combined combined made --cadical sh
other relocated "$dir" combined combined proof made "$dir"
test ! -e made
echo 'Checked that six programs refuse another image.'
finished=yes
