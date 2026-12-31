#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/seed_project
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    msg=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$msg"
}

set -- --evidence inputs --output result --lean-bin=lean
"$bin" options "$@" --jobs 3 --snapshot model --sail-source decoder --archive observations >args
jq -e --slurpfile ref "$here/../seed_checks/fixtures/seed.json" '. == $ref[0][0][0]' args >/dev/null
reject 'choose one to five workers' options "$@" --jobs 6
reject 'use --snapshot, --sail-source and --archive together' options "$@" --snapshot model
reject '' options "$@" --unexpected
reject 'bad retail driver' drivers . "$here/drivers.json"
mkdir -p niuepay-vector/chain niuepay-vector-rebuild/chain
printf changed >niuepay-vector/chain/main.rs
reject 'changed retail driver' drivers . "$here/drivers.json"
for dir in niuepay-vector niuepay-vector-rebuild; do
    printf main >"$dir/chain/main.rs"
    printf check >"$dir/chain/selfcheck.rs"
done
printf '{"main.rs":"%s","selfcheck.rs":"%s"}' "$(digest niuepay-vector/chain/main.rs)" \
    "$(digest niuepay-vector/chain/selfcheck.rs)" >pins
"$bin" drivers . pins >/dev/null
printf changed >niuepay-vector-rebuild/chain/selfcheck.rs
reject 'changed retail driver' drivers . pins

# Real cursor and proof bytes, with a modeled parent project. The three
# expected digests were produced by the original independent implementation.
gzip -dc "$here/fixtures/seed.gz" >seed
gzip -dc "$here/fixtures/plan.gz" >plan
test "$(digest seed)" = ec87aeee718e18a5418a861f9e126703b547b477e0d149909566806a213f78a0
"$bin" unpack . seed >/dev/null
jq -r '.prefixes' plan >prefixes
jq '.batches | keys_unsorted' "$here/proofs.json" >names
cp "$here/images.json" images
printf '{"test":true}' >source
jq -s 'add | map_values("-- fixture\n")' "$here/../grouped_project/prints.json" \
    "$here/../segment_replay/modules.json" >base
"$bin" prepare . "$here/.." 0 >report
test "$(digest prints)" = cd76cadf4cf33436a08e6d840512c73bf4169b3ff972ccfc245822fa87ca6d1f
i=0
while [ "$i" -lt 18 ]; do
    cat "phase$i" >>inputs
    printf 'Lean (version 4.30.0, fixture)\n' >"version$i"
    jq 'map_values({theorems:["claim"]})' "phase$i" >"proved$i"
    i=$((i+1))
done
test "$(digest inputs)" = d7f6b42b21dbabfd2b3819464097da627ba76b4e81688ae607809eba159c2ea8
printf 'other' >version5
reject 'changed Lean compiler' complete . .
cp version0 version5
cp proved5 original
printf '{}' >proved5
reject 'incomplete seed qualification' complete . .
cp original proved5
"$bin" complete . . >terminal
test "$(digest report.json)" = 5b3db149472bb4e3ed8fb0e6b5935d2109348394e47f5b2fcaef931e57019acd
test "$(cat terminal)" = 'Checked 44 modules, 44 theorem reports, 1954 kernel reductions for 1000000 rows.'
reject '' complete . .
printf '[]' >prefixes
reject 'seeded prefix mismatch' prepare . "$here/.." 0
printf '{}' >base
reject 'missing proof inputs' prepare . "$here/.." 0
reject 'wrong retail image' image seed "$here/images.json"
reject 'bad PC recording 0' recordings . .
echo 'Checked 18 proof stages, seeded inputs, driver identities and report refusals.'
