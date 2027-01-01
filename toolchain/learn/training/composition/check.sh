#!/bin/sh
# Learn three previews in succession, then run the combined package.
# Usage: sh check.sh SEED KAMOTSU
set -eu
[ "$#" = 2 ] || { echo 'usage: check.sh SEED KAMOTSU' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-composition.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/cache" "$tmp/work" "$tmp/input"
export LC_ALL=C HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/work" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
cd "$root"
sh toolchain/build-tool.sh "$seed" "$here/main.mkt" "$tmp/check" \
    --std 'binary64 byte_index byte_writer bytes decimal file_args file_buffer file_snapshot float_parse float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json "$here/../ltrain_messages" "$here/../ltrain_timings"
source=$root/examples/learn-shapes
cp -R "$source/Kamotsu.toml" "$source/src" "$source/sequences.json" "$source/graphs.json" "$tmp/input/"
cd "$tmp"

fail() {
    echo "composition failed at $1" >&2
    tail -n 4 events log | cut -c1-400 >&2
    exit 1
}
learn() {
    module=$1
    item=$module::$2
    input=$tmp/$3
    out=$tmp/$4
    shift 4
    "$driver" --package "$input" --message-format json learn --item "$item" --as "$module::preview" \
        --max-error 0 "$@" --out "$out" > events 2> log || fail "$item"
    ./check "$module" events "$out/learn.json" "$item" "$input/learn.json" || fail "$item report"
    for name in samples network channels; do
        cmp "$source/src/$name.spec.mkt" "$out/src/$name.spec.mkt"
        if [ "$name" != "$module" ]; then cmp "$input/src/$name.mkt" "$out/src/$name.mkt"; fi
    done
}
learn samples energy input samples --inputs "$tmp/input/sequences.json" --architecture affine
learn network influence samples network --inputs "$tmp/input/graphs.json" --architecture affine
learn channels brightest network composed --architecture auto --samples 1024
diff -r "$source/src" input/src
"$driver" --package composed fmt --check > events 2> log || fail formatting
"$driver" --package composed --message-format json test --native > events 2> log || fail native
for module in samples network channels; do
    count=$(grep -c '^example ' "$source/src/$module.spec.mkt")
    ./check native events "$module" 0 "$count" || fail "$module native examples"
done

# Only now append the six lengths, eight graphs and four RGB examples.
# Exercise the same malformed graphs as the standalone structured tests.
mv composed/learn.json final-report.json
sh "$here/../../structured_command/unseen.sh" sh-energy > samples.extra
sh "$here/../../structured_command/unseen.sh" sh-influence > network.extra
cp "$here/channels.spec.mkt" channels.extra
for module in samples network channels; do
    printf '\n' >> "composed/src/$module.spec.mkt"
    cat "$module.extra" >> "composed/src/$module.spec.mkt"
done
"$driver" --package composed --message-format json test > events 2> log || fail interpreter
unseen() {
    before=$(grep -c '^example ' "$source/src/$1.spec.mkt")
    ./check unseen events "$1" "$before" "$2" || fail "$1 unseen examples"
}
unseen samples 6
unseen network 8
unseen channels 4
echo 'Three composed native models and 18 unseen interpreter examples passed'
