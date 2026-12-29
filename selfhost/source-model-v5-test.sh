#!/bin/sh
# Check the record update profile against independently exported statements.
set -eu
export LC_ALL=C
derive=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
pkg=$pins/locale
pin=$pins/locale.pin
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-model.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
wire=$work/proof
check=source-model-selections-v5
issue=issue-model-selections-v5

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
"$derive" source-model-candidate-v5 "$pkg" "$work/lock" > "$work/candidate"
cmp "$pin" "$work/candidate"
"$derive" source-model-v5 "$pkg" "$pin" > "$work/coverage"
grep -q ' guarded_fields 40 open 0$' "$work/coverage"
grep -Fxq '104 source model obligations verified, including 0 checked weakenings.' "$work/coverage"
"$derive" "$issue" "$pkg" "$pin" > "$wire"
test "$(wc -l < "$wire")" -eq 104
test "$(grep -c '"profile":"makoto-model-selection/5","method":311}$' "$wire")" -eq 40
"$derive" "$check" "$pkg" "$pin" "$wire" > "$work/replay"
grep -Fxq '104 declared library source proofs independently replayed.' "$work/replay"

# Preserve the v168 frontier. Profile v170 adds one method to v168.
refuse 1 issue-model-selections-v4 "$pkg" "$pin"
refuse 1 source-model-selections-v4 "$pkg" "$pin" "$wire"
sed 's@model/5 archive-coverage-v170@model/4 archive-coverage-v168@' "$pin" > "$work/old"
refuse 1 source-model-v4 "$pkg" "$work/old"
refuse 1 "$check" "$pkg" "$work/old" "$wire"
for edit in 's/v170/v169/' 's@model/5@model/05@' 's/ 104$/ 103/'; do
    sed "$edit" "$pin" > "$work/bad"
    refuse 1 "$issue" "$pkg" "$work/bad"
done
for edit in '1d' '1p' '1s@selection/5@selection/4@' '1s/"ordinary":"sha256:/&f/' \
    '1s/"goal":"sha256:/&f/' 's/"method":311}/"method":0311}/' 's/"method":311}/"method":211}/'; do
    sed "$edit" "$wire" > "$work/bad"
    refuse 1 "$check" "$pkg" "$pin" "$work/bad" --build
done

# A positive weight for the wildcard is a winning update in an empty
# state. Change the selector and rebind both affected example goals.
cp -R "$pkg" "$work/changed"
impl=src/locale.spec.mkt
sed 's/FI_START, 4, 1000, 0/FI_START, 0, 1000, 0/' "$pkg/$impl" > "$work/changed/$impl"
badpin=$pins/locale_false.pin
"$driver" lock "$work/changed" > "$work/changed.lock"
refuse 3 source-model-candidate-v5 "$work/changed" "$work/changed.lock"
refuse 3 source-model-v5 "$work/changed" "$badpin" --build
grep -Fxq 'open locale::@example5#d.example.2' "$work/err"
refuse 1 "$issue" "$work/changed" "$badpin"
sed -e 's/408f68748800ee73c98c787fa7472981894bb45f169af4dbb5ffea6a251c61e8/e420af42c66bf5f3f8f00c91ecf7c83ce38b1b5d8f69424465a6f58b27bb9561/g' \
    -e 's/6caec05a5639297d2e24f760750733ce820acace7413de9351a71b87a229d93b/2e6f3c1e675b2a9c94d86ccaf181d0cf8f178f07203020a671593edcd5320582/g' \
    -e 's/a097ab74e77cff1ad9d1dcc560b6b87b267d72ed73e7efb99e6b10d1d850d2fd/1dc762636e70ff04feb898f8333f673045da672cfb0398543dac54cd8552a282/g' \
    "$wire" > "$work/rebound"
test "$(grep -c 'e420af42c66bf5f3' "$work/rebound")" -eq 104
grep -q '"goal":"sha256:2e6f3c1e675b2a9c.*"ordinary":"sha256:2e6f3c1e675b2a9c' "$work/rebound"
grep -q '"goal":"sha256:1dc762636e70ff04.*"ordinary":"sha256:1dc762636e70ff04' "$work/rebound"
refuse 1 "$check" "$work/changed" "$badpin" "$work/rebound" --build-checked

# The reached assignment must transfer the actual weight.
cp "$pkg/$impl" "$work/changed/$impl"
sed 's/state.wildcard_weight = quality;/state.wildcard_weight = 0;/' \
    "$pkg/src/locale.mkt" > "$work/changed/src/locale.mkt"
"$driver" lock "$work/changed" > "$work/changed.lock"
refuse 3 source-model-candidate-v5 "$work/changed" "$work/changed.lock"
cp "$pkg/src/locale.mkt" "$work/changed/src/locale.mkt"

# Recompute each source lock to exercise constant and visibility checks.
for edit in 's/pub const GW_START: GwState = .*/pub const GW_START: GwState = GW_START;/' \
    's/pub const FI_START: FiState/pub const FI_START: Invalid/' \
    's/pub const GW_START: GwState/pub const GW_START: FiState/' \
    's/pub enum Language/enum Language/'; do
    sed "$edit" "$pkg/$impl" > "$work/changed/$impl"
    "$driver" lock "$work/changed" > "$work/changed.lock"
    refuse 1 source-model-candidate-v5 "$work/changed" "$work/changed.lock"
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
echo 'Checked 104 record update source claims, 40 guarded field proofs and a fully rebound false example.'
