#!/bin/sh
# Check both arms of Result<usize,i64> in a real import and a local
# module. The three independent S0 archives include the constructor,
# discriminator and projection equations.
set -eu
export LC_ALL=C
test "$#" = 3
derive=$1
driver=$2
standard=$3
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-file-buffer.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
TOML
prepare() {
    "$driver" lock "$pkg" > "$work/lock"
    "$driver" locked "$pkg" "$work/lock" > "$work/input"
    "$driver" source "$pkg" | cmp - "$work/input"
    printf 'makoto-source-payload/2 %s sha256:%s sha256:%s 30\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$(digest < "$work/input")" "$1" > "$work/expected"
}
check() {
    prepare "$1"
    "$derive" source-payload-candidate-v2 "$pkg" > "$work/pin"
    cmp "$work/expected" "$work/pin"
    "$derive" issue-payload-v2 "$pkg" "$work/pin" > "$work/wire"
    test "$(wc -l < "$work/wire")" -eq 30
    for method in 1300 1301 1302; do
        grep -q '"method":'"$method"'}' "$work/wire"
    done
    "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" > "$work/result"
    grep -Fx '30 declared source payload proofs independently replayed.' "$work/result" > /dev/null
    "$derive" evidence-lock-v1 payload-v2 "$work/pin" | cmp - "$work/lock"
    for mode in build build-checked; do
        "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" "--$mode" > "$work/built.c"
        "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/locked.c"
        test -s "$work/built.c"
        cmp "$work/locked.c" "$work/built.c"
        "${CC:-cc}" -std=c11 -O0 "$work/built.c" -o "$work/bin"
        "$work/bin"
    done
    reject 3 source-payload-candidate-v1 "$pkg"
    reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/wire"
    for edit in '$d' '1p' 's|selection/2|selection/1|' 's/"method":1300/"method":1301/' \
        's/"method":1301/"method":01301/' 's/"method":1302/"method":1300/' \
        's/::refill#s8[.]postcondition[.]1/::refill#s8.postcondition.2/'; do
        sed "$edit" "$work/wire" > "$work/bad"
        if cmp -s "$work/wire" "$work/bad"; then exit 1; fi
        reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/bad"
    done
}
printf 'use std::file_buffer::refill;\nfn main() {}\n' > "$pkg/src/main.mkt"
check 509fa858211684d8032699b191592db9fa5b8a5ab1641f48b2ceff0b00e1b0bc
printf 'mod test;\nuse test::refill;\nfn main() {}\n' > "$pkg/src/main.mkt"
for ext in mkt spec.mkt; do cp "$standard/file_buffer.$ext" "$pkg/src/test.$ext"; done
check 255af0bf23e29e1014fc5d2b8000e8e77c2266479107f154a91ffb566e75b18c

# Return the wrong error for invalid offsets. Both the result domain
# and the original example proposition change in the S0 export.
sed '/, 1, 0) admits Err/s/Err(-22)/Err(-23)/' "$pkg/src/test.spec.mkt" > "$work/changed"
if cmp -s "$work/changed" "$pkg/src/test.spec.mkt"; then exit 1; fi
mv "$work/changed" "$pkg/src/test.spec.mkt"
prepare 4d140567f73c17b498be520aa9997fda6a0cf798cc276b02aa1420eeed4405ea
failure='test::@example3#d.example.2'
reject 3 source-payload-candidate-v2 "$pkg"
grep -Fq "$failure" "$work/err"
reject 3 issue-payload-v2 "$pkg" "$work/expected"
grep -Fq "$failure" "$work/err"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/wire"
base=$( { printf 'makoto.payload-selection.v2\000'; cat "$work/expected"; } | digest)
awk -v base="$base" '
    BEGIN {FS = "\""; OFS = "\""}
    NR == 25 {
        if ($8 != "sha256:df67d1b1418afcb265ea0e6fde6a88139a74ea26405186dbaf0c3ed1045ddf5e") exit 1
        $8 = "sha256:ae159bce8242ea741bf881fc07598f9c2bcf293075a248146acb1f4bb0a2b96b"
    }
    NR == 26 {
        if ($8 != "sha256:e5c6106d5ba8bad9d716dcedfaf9b15059a6d5baedfbeefede235be805dce2b9") exit 1
        $8 = "sha256:1c1a01d93e31e5f89ccd3fc62ce46c520ccdb4c4e4bd13eb1e39475d21cc386b"
    }
    {$4 = "sha256:" base; print}
' "$work/wire" > "$work/rebound"
reject 1 source-payload-v2 "$pkg" "$work/expected" "$work/rebound"
grep -Fq "$failure" "$work/err"
echo 'Matched 30 file buffer proofs for each spelling, four locked builds and a rebound false example.'
