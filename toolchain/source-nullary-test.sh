#!/bin/sh
# Closed arrays under the narrow graph profile. The source and both
# statement digests come from independent ordinary S0 exports.
set -eu
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nullary.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
d=$work/nullary
mkdir -p "$d/src";cat > "$d/Kamotsu.toml" <<'TOML'
[package]
name = "nullary"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"

[library]
modules = ["cells"]
TOML
cat > "$d/src/cells.spec.mkt" <<'SPEC'
spec fn initial() -> [u8; 4] {
    [0u8; 4].update(3, 2)
}
spec fn changed() -> [u8; 4] {
    initial().update(0, 1).update(2, 9)
}
pub fn byte(v: u8) -> u8
    ensures result == v;
SPEC
printf '%s\n' 'pub fn byte(v: u8) -> u8 { v }' > "$d/src/cells.mkt"

refuse() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected $expected with empty output from $*" >&2
        exit 1
    fi
}

reference() {
    printf 'makoto-source-model/8 archive-coverage-v176 sha256:%s sha256:%s sha256:%s 6\n' "$1" "$2" "$2" > "$work/pin"
}

exercise() {
    "$driver" lock "$d" > "$work/lock"
    "$derive" source-model-candidate-v8 "$d" "$work/lock" > "$work/candidate"
    cmp "$work/pin" "$work/candidate"
    refuse 1 source-model-candidate-v7 "$d" "$work/lock"
    refuse 3 source-model-candidate-v6 "$d" "$work/lock"
    "$derive" issue-model-selections-v8 "$d" "$work/pin" > "$work/proof"
    [ "$(wc -l < "$work/proof")" -eq 6 ]
    grep -q 'cells::changed#d.spec_wf.2.*"method":313}' "$work/proof"
    for action in build build-checked; do
        "$derive" source-model-selections-v8 "$d" "$work/pin" "$work/proof" "--$action" > "$work/verified"
        "$driver" "$action-locked" "$d" "$work/lock" > "$work/locked"
        cmp "$work/verified" "$work/locked"
    done
    sed 's/"method":313}/"method":314}/' "$work/proof" > "$work/edited"
    refuse 1 source-model-selections-v8 "$d" "$work/pin" "$work/edited" --build
}

reference 8f6993227c58aed51d2a50809100aac1e4086e4aaf2462a913b6a20d83c2482e \
    45be27b87ebc212193f14f6c844451efa431fc2cf4a5f3c4cc2e3042b72f6c0a
exercise
spec=$d/src/cells.spec.mkt
cp "$spec" "$work/original"
sed 's/initial().update(0, 1).update(2, 9)/initial().update(3, 1).update(0, 9)/' "$work/original" > "$spec"
refuse 1 issue-model-selections-v8 "$d" "$work/pin"
reference 5bd9c612ff0aa9ca4b85ba3a5d1e9ec344d6b3f6c8449ccee6930206de1212b7 \
    6fc2070a787964e07c2c689d9d256ae46c8875975be12e1ca3614797d31fe38a
exercise
sed 's/update(2, 9)/update(4, 9)/' "$work/original" > "$spec"
refuse 1 source-model-candidate-v8 "$d" "$work/lock"
"$driver" lock "$d" > "$work/lock"
refuse 3 source-model-candidate-v8 "$d" "$work/lock"
grep -Fxq 'open cells::changed#d.spec_wf.2' "$work/err"
reference 8d0c6f9965f91db259a87a94e3e6408c72ac6e9d7c73b80156d064d039d97a5d \
    f0911bbf3be457a9a0d21ced6eb6f677ffe7e1b0387c1c31add0f39c5f4bb16f
refuse 3 source-model-v8 "$d" "$work/pin" --build
grep -Fxq 'open cells::changed#d.spec_wf.2' "$work/err"
refuse 1 issue-model-selections-v8 "$d" "$work/pin"
refuse 1 source-model-selections-v8 "$d" "$work/pin" "$work/proof" --build-checked
echo 'Checked closed byte arrays, changed indices, bad evidence and an out-of-bounds update.'
