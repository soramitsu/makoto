#!/bin/sh
# Check the filesystem profile against independently exported statements.
set -eu
export LC_ALL=C
derive=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pkg=$pins/tempfile
pin=$pins/tempfile.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-files-model.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
wire=$work/proof
check=source-model-selections-v3
issue=issue-model-selections-v3

refuse() {
    need=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$need" ] || [ -s "$work/out" ]; then
        cat "$work/err" >&2
        echo "Expected status $need and empty output from $*" >&2
        exit 1
    fi
}

"$driver" lock "$pkg" > "$work/lock"
"$derive" source-model-candidate-v3 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" source-model-v3 "$pkg" "$pin" > "$work/coverage"
grep -q ' byte_prefixes 12 open 0$' "$work/coverage"
grep -Fxq '136 source model obligations verified, including 0 checked weakenings.' "$work/coverage"
"$derive" "$issue" "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 136
test "$(grep -c '"profile":"makoto-model-selection/3","method":193}$' "$wire")" -eq 12
"$derive" "$check" "$pkg" "$pin" "$wire" > "$work/replay"
grep -Fxq '136 declared library source proofs independently replayed.' "$work/replay"

# Preserve the v154 frontier. Profile v166 adds one method to v154.
refuse 1 issue-model-selections-v2 "$pkg" "$pin"
refuse 1 source-model-selections-v2 "$pkg" "$pin" "$wire"
sed 's@model/3 archive-coverage-v166@model/2 archive-coverage-v154@' "$pin" > "$work/old"
refuse 1 source-model-v2 "$pkg" "$work/old"
refuse 1 "$check" "$pkg" "$work/old" "$wire"
for edit in 's/v166/v165/' 's@model/3@model/03@' 's/ 136$/ 135/'; do
    sed "$edit" "$pin" > "$work/bad"
    refuse 1 "$issue" "$pkg" "$work/bad"
done
for edit in '1d' '1p' '1s@selection/3@selection/2@' '1s/"ordinary":"sha256:/&f/' \
    '1s/"goal":"sha256:/&f/' 's/"method":193}/"method":0193}/' 's/"method":193}/"method":188}/'; do
    sed "$edit" "$wire" > "$work/bad"
    refuse 1 "$check" "$pkg" "$pin" "$work/bad" --build
done

# The two inputs share both initial bytes. A common prefix of one
# contradicts their checked mismatch condition. Change the assertion
# and bind the old methods to every freshly exported goal identity.
cp -R "$pkg" "$work/changed"
impl=src/named_temp.mkt
sed 's/assert shared == 2;/assert shared == 1;/' "$pkg/$impl" > "$work/changed/$impl"
badpin=$pins/tempfile_false.pin
"$driver" lock "$work/changed" > "$work/changed.lock"
refuse 3 source-model-candidate-v3 "$work/changed" "$work/changed.lock"
refuse 3 source-model-v3 "$work/changed" "$badpin" --build
grep -Fxq 'open named_temp::suffixes_outside_the_initialized_prefix_do_not_distinguish_names#s4.assert.1' "$work/err"
refuse 1 "$issue" "$work/changed" "$badpin"
sed -e 's/43b1d3857882ecf76f161d59e690640669a16545439ad7be8c44e0c502d26592/88e96c1e539fce939ad67e06352cca5cf80bbc8556c31df2027c35f4e92e6b03/g' \
    -e 's/cd1bc9091944d5d8bb687a3eeb1534606c5969e4936fafc5244d009f580d01ad/2277f238904630fb08613b94fc427aca7ebf0bb13dcef775a2b033acf28f033f/g' \
    "$wire" > "$work/rebound"
test "$(grep -c '88e96c1e539fce93' "$work/rebound")" -eq 136
grep -q '"goal":"sha256:2277f238904630fb.*"ordinary":"sha256:2277f238904630fb' "$work/rebound"
refuse 1 "$check" "$work/changed" "$badpin" "$work/rebound" --build-checked

# Recompute each source lock to test unsupported host operations.
for edit in 's/os_open(\&stage/os_open(\&mut stage/' 's/os_sync(/ffi::os_sync(/' \
    's/os_open(\&stage, stage_len, 1)/os_open(\&stage, stage_len, 256)/' 's/os_link(/os_mkdir(/'; do
    sed "$edit" "$pkg/$impl" > "$work/changed/$impl"
    "$driver" lock "$work/changed" > "$work/changed.lock"
    refuse 1 source-model-candidate-v3 "$work/changed" "$work/changed.lock"
done

if [ "${3:-}" = full ]; then
    for mode in build build-checked; do
        "$derive" "$check" "$pkg" "$pin" "$wire" "--$mode" > "$work/proved.c"
        "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/locked.c"
        cmp "$work/proved.c" "$work/locked.c"
        cc -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$work/proved.c" -o "$work/suite"
        (cd "$work" && ./suite)
    done
fi
echo 'Checked 136 filesystem source claims, 12 byte prefix proofs and a fully rebound false assertion.'
