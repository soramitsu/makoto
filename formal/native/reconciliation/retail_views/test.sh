#!/bin/sh
# Golden bytes for the former independent observer, recorder and replay reports.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/retail_views
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
f=$here/fixtures
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    grep -qx 'invalid retail evidence' err
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
profiles=$f/profiles.json
reference=$f/reference.json
build=$f/build.json
"$bin" expected "$profiles" "$reference" "$build" >bundle
test "$(digest bundle)" = f5461eaf07cee3330363d25ad5a58e1cb24e4eb5cba15e2aac4ff0e663b2a22d
for edit in '.full_schedule = false' '.uninterrupted = false' '.matched_packets[11].offset += 1' \
            '.observations[0].final = "ABORT"' '.steps -= 1' 'del(.visible[4])' \
            '.visible[3].index = 2' '.samples += 1' '.final_pc += 4' '.packet_bytes -= 1'; do
    jq "$edit" "$reference" >changed
    reject expected "$profiles" changed "$build"
done
printf '{}' >empty
reject expected "$profiles" "$reference" empty
mkdir archive
for k in integrated-build integrated-report constraint-policy-build constraint-policy-report streams report; do
    jq -j --arg file "$k.json" '.[$file]' bundle >"archive/$k.json"
done
"$bin" archive bundle archive >accepted
printf x >archive/extra
reject archive bundle archive
rm archive/extra
printf x >>archive/report.json
reject archive bundle archive
jq -j '.["report.json"]' bundle >archive/report.json

# Use a short file per stream. Only this synthetic stream table is changed.
printf 'fixture' >sample
jq --arg pin "$(digest sample)" \
    '.["streams.json"] |= (fromjson | map_values($pin) | tojson)' bundle >recording
mkdir -p root/run
jq -r 'keys[]' archive/streams.json | while IFS= read -r k; do
    mkdir -p "root/run/$(dirname "$k")"
    cp sample "root/run/$k"
done
jq 'del(.profile,.model_sha256,.runtime_sources)' "$reference" >observed
printf '{}' >versions
for k in integrated constraint-policy; do
    cp "archive/$k-build.json" root/build.json
    cp "archive/$k-report.json" root/report.json
    "$bin" observed "$k" "$profiles" root/build.json versions observed >measured
    cmp "archive/$k-report.json" measured
    jq '.inputs["armv9.o"] = "other"' root/build.json >changed
    reject observed "$k" "$profiles" changed versions observed
    test "$("$bin" recording "$k" recording root)" = 105
    printf x >>root/report.json
    reject recording "$k" recording root
    cp "archive/$k-report.json" root/report.json
    printf x >>root/run/32/pc.bin
    reject recording "$k" recording root
    rm root/run/32/pc.bin
    reject recording "$k" recording root
    ln -s ../opening.bin root/run/32/pc.bin
    reject recording "$k" recording root
    rm root/run/32/pc.bin
    cp sample root/run/32/pc.bin
    cp sample root/run/extra
    reject recording "$k" recording root
    rm root/run/extra
done

"$bin" runner "$reference" "$f/sources.json" "$f/request" "$f/runs.json" archive/report.json >replay
test "$(digest replay)" = 6e21d47a4101614449474606e77817db75d7b6d2ed7be9484f148ae4305ad4f9
for edit in '.retail.execution.pc += 1' 'map_values(.execution.reads += 1)' \
            'map_values(del(.controls["4"]))' 'map_values(.execution.result = "00")' \
            'map_values(.execution.schedule_sha256 = "other")'; do
    jq "$edit" "$f/runs.json" >changed
    reject runner "$reference" "$f/sources.json" "$f/request" changed archive/report.json
done
reject runner "$reference" "$f/sources.json" sample "$f/runs.json" archive/report.json
reject schedule root/run

if test -n "${MAKOTO_TEST_RETAIL_HISTORY:-}"; then
    zeros() { dd if=/dev/zero bs="$1" count=1 2>/dev/null; }
    { zeros 8; printf '\300\047\011\000\000\000\000\000'; zeros 4976; } >state
    zeros 2400000 >pc
    i=0
    while test "$i" -lt 32; do
        cp state "root/run/$i/out"
        cp pc "root/run/$i/pc.bin"
        i=$((i + 1))
    done
    { zeros 8; printf '\133\106\015\000\000\000\000\000'; zeros 4976; } >root/run/32/out
    zeros 3479916 >root/run/32/pc.bin
    "$bin" schedule root/run >schedule
    test "$(digest schedule)" = 67a15a020c2217927ac48d153d643c081ef43ff8385272cd15ea0ad4b16a2cde
    cp pc root/run/32/pc.bin
    reject schedule root/run
fi
echo 'Checked six retail reports, both 105-stream recordings and independent runner results.'
