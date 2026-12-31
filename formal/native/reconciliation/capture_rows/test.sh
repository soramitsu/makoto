#!/bin/sh
# Check both the full independent stream and the retained report.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$dir/capture_rows
    sh "$here/../receipt_build.sh" capture_rows "$bin"
else
    bin=$1
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted a change to $reason" >&2
        exit 1
    fi
    grep -Fxq "$reason" "$dir/error"
    test ! -s "$dir/out"
}

"$bin" input capture_probe.rs "$here/../capture_probe.rs" | grep -qx true
reject 'capture probe local Rust observer changed' input capture_probe.rs "$here/report.json"
reject 'capture probe different freshly built object' input kernel.o "$here/report.json"
reject 'capture probe different selfcheck.rs' input selfcheck.rs "$here/report.json"
"$bin" metadata >"$dir/pins"
jq -e --slurpfile pins "$dir/pins" 'contains($pins[0])' "$here/report.json" >/dev/null
jq -r '.rustc, ("host: " + .host)' "$dir/pins" >"$dir/version"
test "$("$bin" compiler "$dir/version")" = true
sed 's/host:/target:/' "$dir/version" >"$dir/bad"
if "$bin" compiler "$dir/bad"; then exit 1; fi
"$bin" cc-flags >"$dir/args"
jq -r '.cc_flags[]' "$dir/pins" | cmp "$dir/args" -
"$bin" rust-flags >"$dir/args"
jq -r '.flags[]' "$dir/pins" | cmp "$dir/args" -
mkdir "$dir/run" "$dir/checked"
reject 'capture probe missing or indirect main.rs' inputs "$dir/run"
reject 'capture probe missing or indirect main.rs' snapshot "$dir/run" "$dir/checked"
ln -s "$here/report.json" "$dir/run/main.rs"
reject 'capture probe missing or indirect main.rs' inputs "$dir/run"
reject 'capture probe missing or indirect main.rs' snapshot "$dir/run" "$dir/checked"
rm "$dir/run/main.rs"
cp "$here/report.json" "$dir/wrong.json"
ln "$dir/wrong.json" "$dir/run/main.rs"
reject 'capture probe different main.rs' inputs "$dir/run"
reject 'capture probe different main.rs' snapshot "$dir/run" "$dir/checked"
if CAPTURE_ROWS="$bin" bash "$here/../capture_probe.sh" --run "$dir/run" \
    --report "$here/report.json" --independent --controls >"$dir/out" 2>"$dir/error"; then exit 1; fi
grep -Fxq 'capture probe different main.rs' "$dir/error"
test ! -s "$dir/out"

# Golden stream from the independent reference, including raw live bytes,
# capacities, growth cases, prefix ledgers, defects and both retries.
"$bin" stream >"$dir/stream"
test "$(digest "$dir/stream")" = 94ee1a8fa2293ecb1e1c919e328d045d1f4b818ed9522c2ec39e76a045e62f60
"$bin" trace "$dir/stream" >"$dir/report"
cmp "$here/report.json" "$dir/report"
"$bin" report >"$dir/fresh"
cmp "$here/report.json" "$dir/fresh"
# The independent bounded projection requests the eight physical columns
# followed by the same report, including balances at all four stops.
"$bin" columns >"$dir/columns"
test "$(digest "$dir/columns")" = 6d59d46e7fade14183250e3b182bc0a0dbbbeebdc1db4fc09cca1b93b34a5d1a
tail -c 24944 "$dir/columns" | cmp "$here/report.json" -
"$bin" chunks >"$dir/chunks"
jq -S -c . "$dir/chunks" >"$dir/ordered"
test "$(digest "$dir/ordered")" = c76679c82f707f3d82c4cd092ee915dddc744be6ee7e1b13fbf745fc67b3363e
if "$bin" check-chunks "$dir/columns"; then exit 1; fi

# Repack the pinned columns independently of the reader's batch offsets.
tools=${MAKOTO_TOOLS:-$here/../../../../target/selfhost}
"$tools/makoto-seed" <"$here/pack.mkt" >"$dir/pack.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$dir/pack.c" -o "$dir/pack"
"$dir/pack" <"$dir/columns" >"$dir/batches"
"$bin" check-chunks "$dir/batches" >"$dir/observed"
cmp "$dir/chunks" "$dir/observed"
# Change the first live kind byte while preserving every header and length.
printf '\377' | dd of="$dir/batches" bs=1 seek=72 conv=notrunc 2>/dev/null
if "$bin" check-chunks "$dir/batches" >"$dir/out"; then exit 1; fi
test ! -s "$dir/out"

"$bin" summary "$here/report.json" >"$dir/summary"
grep -qx 'Checked 576 edge cases and 1000000 retail rows' "$dir/summary"
grep -qx 'Checked 26 defects with retries and 2 unchanged payments' "$dir/summary"
"$bin" check "$here/report.json" | grep -qx true
"$bin" controls "$here/report.json" >"$dir/labels"
test "$(digest "$dir/labels")" = 8d9d78fa836ddd2009a63eb908a2f2e6238c9e7f272060e9510dd6ee55819532
sed 's/"rows": 1000000/"rows": 999999/' "$here/report.json" >"$dir/bad"
reject 'capture probe retail digests or sums' check "$dir/bad"
sed 's/"capture_bytes": 8/"capture_bytes": 16/' "$here/report.json" >"$dir/bad"
reject 'capture probe layout, growth or projection' check "$dir/bad"
printf x >>"$dir/stream"
reject 'capture probe unexpected probe bytes' trace "$dir/stream"
printf '\377' | dd of="$dir/stream" bs=1 seek=45000000 conv=notrunc 2>/dev/null
reject 'capture probe assessed_fee bytes' trace "$dir/stream"
printf '\377' | dd of="$dir/stream" bs=1 seek=128 conv=notrunc 2>/dev/null
reject 'capture probe capacity' trace "$dir/stream"

# Supply one targeted word in the template. Full image verification
# and edits against the regenerated historical source run separately.
mkdir "$dir/modules"
for src in "$here"/../Capture*.lean; do cp "$src" "$dir/modules/"; done
sed 's/@DISPATCH@/[0xd63f0120]/' "$here/../CaptureCode.lean.in" >"$dir/modules/CaptureCode.lean"
for src in "$dir/modules/"*.lean; do
    name=${src##*/}
    jq -n --arg name "${name%.lean}" --rawfile source "$src" '{($name):$source}'
done | jq -s 'add' >"$dir/sources"
printf 'a [propext]\nb\n' >"$dir/log"
"$bin" reader "$dir/sources" "$here/../proof_series/capture.json" "$dir/log" >"$dir/edits"
test "$(digest "$dir/edits")" = f2650318679405a5b68aca5ad6814941efd47926acba482252025cc3a7816046
jq -n '{main:{start:4294981200,vtable:4295345056},vtables:{entries:[[],[0,8,8,9,123,123]]},
        body:[range(1564)|0]}' >"$dir/image"
"$bin" image "$dir/image" >"$dir/loader"
jq -e 'length == 8 and .[0][2:] == [4295345096,123] and
       (.[5:]|map(.[2:])) == [[80,32],[162,32],[171,32]]' "$dir/loader" >/dev/null
echo 'capture: 576 edge cases, 61 growth checks, 1,000,000 rows, 12 refusals, 26 defects and 33 report changes passed'
