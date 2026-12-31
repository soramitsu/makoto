#!/bin/sh
# Compare the validator's host records, the Lean interpretation and the five
# Windows inventory and trial transcripts, with a new proof directory.
set -eu
usage() {
    echo 'Usage: sh windows_host.sh --work NEW --inputs DIR --reviewed DIR --provider DIR --checked DIR'
}
fail() { echo "$*" >&2; exit 2; }
work='' inputs='' reviewed='' provider='' checked=''
while [ "$#" -gt 0 ]; do
    case "$1" in --help|-h) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --work) work=$2;;
        --inputs) inputs=$2;;
        --reviewed) reviewed=$2;;
        --provider) provider=$2;;
        --checked) checked=$2;;
        *) fail "unknown option $1";;
    esac
    shift 2
done
[ -n "$work" ] && [ -n "$inputs" ] && [ -n "$reviewed" ] && [ -n "$provider" ] &&
    [ -n "$checked" ] || { usage >&2; exit 2; }
absolute() { (CDPATH='' cd -- "$1" && pwd -P); }
here=$(absolute "$(dirname "$0")")
root=$(absolute "$here/../../../..")
inputs=$(absolute "$inputs")
checked=$(absolute "$checked")
mkdir "$work"
work=$(absolute "$work")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(absolute "$tmp")
if [ -z "${S1_SITES:-}" ]; then S1_SITES=$(sh "$here/service_build.sh" s1_sites "$tmp"); fi
if [ -z "${S1_CONTRACTS:-}" ]; then S1_CONTRACTS=$(sh "$here/service_build.sh" s1_contracts "$tmp"); fi
if [ -z "${S1_GOALS:-}" ]; then S1_GOALS=$(sh "$here/service_build.sh" s1_goals "$tmp"); fi
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(sh "$here/service_build.sh" s1_calls "$tmp"); fi
export S1_CALLS
pkg=$here/inventory/hosts
mkdir "$tmp/hosts"
sh "$pkg/build.sh" "$tmp/hosts"
# Build the observer against a copy of the production modules.
tree=$work/source
sh "$here/observers/freeze.sh" copy "$root" "$tree" toolchain/base toolchain/core toolchain/image \
    toolchain/syntax toolchain/validate toolchain/front toolchain/obligations toolchain/nativeproof toolchain/interp
if [ -z "${S1_PRODUCTION_OBSERVER:-}" ]; then
    S1_PRODUCTION_OBSERVER=$tmp/production
    sh "$tree/formal/lean/audit/S1/observers/build.sh" "${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}" \
        "$S1_PRODUCTION_OBSERVER" production
fi
"$S1_PRODUCTION_OBSERVER" --hosts "$work"
observe() {
    "$tmp/hosts/target/debug/s1_hosts" "$pkg/rules.json" "$work/hosts.json" \
        "$tree/std/intrinsics.spec.mkt" "$1"
}
observe --controls >"$work/HostTable.lean"
observe --observed >"$work/HostObserved.lean"
observe --shapes >"$tmp/shapes"
echo 'Checked 13 declaration and 7 production host controls, including 4 alternative Lean shapes'
echo "Observed $(awk 'END {print NR}' "$tmp/shapes") host signatures, effects, status bounds and write windows"
archive() {
    case "$1" in crypto|tls) echo "$provider/$1.zip";; *) echo "$reviewed/$1.zip";; esac
}
names='gate files echo crypto tls'
set --
for name in $names; do
    cp "$inputs/$name.json" "$inputs/$name.ukehi" "$tmp/"
    cp "$(archive "$name")" "$tmp/$name.zip"
    "$S1_CONTRACTS" member "$tmp/$name.zip" "$name.ofuda" >"$tmp/$name.ofuda"
    "$S1_GOALS" --release "$name" "$tmp/$name.ukehi" "$tmp/$name.ofuda" >/dev/null
    set -- "$@" "$tmp/$name.json"
done
"$S1_SITES" sites "$work/hosts.json" "$tmp/shapes" "$tmp" "$tmp/sites" >"$tmp/report"
sh "$root/formal/native/s1_sites/replay.sh" "$work" "$checked" "$tmp"
export LEAN_PATH="$work/proof" LEAN_NUM_THREADS=1
ulimit -s "$(ulimit -H -s)"
probe() {
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$@"
}
probe "$here/HostInputs.lean" "$@" >"$tmp/observed"
cmp "$tmp/sites" "$tmp/observed"
for reader in GateInputs GateLiveProbe GateRawProbe GateRawTypedProbe GateDriveProbe; do
    probe "$here/$reader.lean" "$tmp/gate.json"
done
probe "$here/HostPrefixProbe.lean" "$tmp/crypto.json"
for name in $names; do
    cmp "$inputs/$name.json" "$tmp/$name.json"
    cmp "$inputs/$name.ukehi" "$tmp/$name.ukehi"
    cmp "$(archive "$name")" "$tmp/$name.zip"
done
sh "$here/observers/freeze.sh" check "$root" "$tree"
cp "$tmp/sites" "$work/sites.txt"
cat "$tmp/report"
