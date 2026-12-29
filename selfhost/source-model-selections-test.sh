#!/bin/sh
# Each modern receipt identifies both the ordinary claim checked by
# its method and the published statement obtained by weakening.
set -eu
derive=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-selections.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
reject() {
    rc=0
    "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected rejection without output from $*" >&2
        exit 1
    fi
}
check() {
    version=$1
    pkg=$pins/$2
    pin=$pins/$3.pin
    wire=$work/$3.wire
    cmd=source-model-selections-v$version
    "$derive" "issue-model-selections-v$version" "$pkg" "$pin" > "$wire"
    [ "$(wc -l < "$wire")" -eq "$4" ]
    [ "$(grep -Fc "\"profile\":\"makoto-model-selection/$version\"" "$wire")" -eq "$4" ]
    # A changed formula must have a separate ordinary identity.
    awk -F '"' -v n="$4" -v changed="$5" '
        $6 != "goal" || $14 != "ordinary" { bad=1 }
        $8 != $16 { count++ }
        END { exit (bad || NR != n || count+0 != changed) }
    ' "$wire"
    "$derive" "$cmd" "$pkg" "$pin" "$wire"
    "$driver" lock "$pkg" > "$work/lock"
    for mode in build build-checked; do
        "$derive" "$cmd" "$pkg" "$pin" "$wire" "--$mode" > "$work/verified.c"
        "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/plain.c"
        cmp "$work/plain.c" "$work/verified.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/verified.c" -o "$work/check"
        "$work/check"
    done
}

check 1 model_sample model_sample 11 2
# Digests from the two independent Ukehi exports, with the original
# declaration and with only the contract_model annotation removed.
goal=175faff8d7d56ff4196c36c23696bd7c4efa71014e11366a84510155dde194f6
ordinary=1121a830f2ca5fc4d247bd8e0503e883d2729f2a5390bf1f09f0fe54a75fc2ce
grep -Fq "\"goal\":\"sha256:$goal\",\"id\":\"model_sample::copied#s1.postcondition.1\",\"ordinary\":\"sha256:$ordinary\"" "$wire"
for change in "s/$goal/$ordinary/" "s/$ordinary/$goal/" \
    '1s/"ordinary":/"extra":/' '1s/"method":[0-9]*/"method":0/' \
    '1s/sha256:9/sha256:a/' '1s@model-selection/1@source-selection/1@' '1d' '2p'; do
    sed "$change" "$wire" > "$work/bad"
    if cmp -s "$work/bad" "$wire"; then exit 1; fi
    reject "$derive" "$cmd" "$pkg" "$pin" "$work/bad" --build
done
reject "$derive" source-selections-v1 "$pkg" "$pin" "$wire"
reject "$derive" source-model-selections-v2 "$pkg" "$pin" "$wire"
reject "$derive" issue-model-selections-v1 "$pins/aead" "$pins/aead.pin"
# Change the assertion and rebind every affected identity. Matching
# its two formula hashes cannot make the old proof method succeed.
cp -Rp "$pkg" "$work/false"
sed 's/let want = \[1u8, 2\];/let want = [1u8, 3];/' "$pkg/src/model_sample.mkt" > "$work/false/src/model_sample.mkt"
sed -e 's/9ee5532225c1f9af2ee90daaa642ddcc1d7e51e8ecd50ccb9012f91cf29974eb/5aae99a170a585435fd606a0a2cf5418899209920cb7005be208184e4276d2e6/' \
    -e 's/059ae4525a738d3d772e6d41f225f5e5f6827179c47f56be853b582cef8afd6c/037074805c34b9ce1c921aa5bd29c2db04c3b37737d0a0543198d1ff518ef451/' \
    -e 's/5e5216789cf5e5297a0da5fcd9e4dfa2cd64297cf9c978bb9f7a6ecee531cc09/8167789aea65b95a96c8d12eeead253fc67a389e50bbff9168cbefeb1c364f74/' \
    "$wire" > "$work/rebound"
grep -Fq 'sha256:8167789aea' "$work/rebound"
reject "$derive" issue-model-selections-v1 "$work/false" "$pins/model_false.pin"
reject "$derive" "$cmd" "$work/false" "$pins/model_false.pin" "$work/rebound" --build-checked
check 1 model_branches model_branches 11 1
check 2 zeroize zeroize 9 0
[ "$(grep -Fc '"method":156}' "$wire")" -eq 1 ]
sed 's/"method":156}/"method":283}/' "$wire" > "$work/changed"
reject "$derive" "$cmd" "$pkg" "$pin" "$work/changed"
echo 'Verified both builds for 31 model statements and rejected altered ordinary and published identities.'
if [ "${3:-}" = full ]; then
    check 1 model-closure/norito norito-modern 2852 12
fi
