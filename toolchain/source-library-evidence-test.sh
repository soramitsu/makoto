#!/bin/sh
# The independent S0 syntax export for this 0.1 package has 3,135 bytes
# and 13 claims. The local /4 wires use a separate base from S0's /3.
set -eu
if [ "$#" != 3 ]; then echo "usage: $0 DERIVE DRIVER ISSUER" >&2; exit 2; fi
derive=$1
driver=$2
issuer=$3
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-library-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
pkg=$work/sample
pin=$work/source.archive
claims=$work/claims
wire=$work/proofs
mkdir "$pkg" "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "small"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["numbers"]
MANIFEST
cat > "$pkg/src/numbers.mkt" <<'BODY'
pub fn identity(x: usize) -> usize { x }
pub fn plus(x: u32, y: u32) -> u64 { (x as u64) + (y as u64) }
BODY
cat > "$pkg/src/numbers.spec.mkt" <<'SPEC'
pub fn identity(x: usize) -> usize ensures result == x;
example identity(13) == 13;
example identity(0) != 1;
pub fn plus(x: u32, y: u32) -> u64
    ensures result as int == x as int + y as int;
example plus(1, 2) == 3;
example plus(3, 4) != 42;
SPEC
cat > "$pin" <<'PIN'
makoto-source-archive/1 archive-coverage-v151 sha256:9d73e3ce742291c3f10c8ce65554a00caec93ecc462ef979770b136c882bd4b4 sha256:1d4faa18ed725cc938409e11d79faed6805d8f4ad739836bdb602c1bc7828535 13
PIN

reject() {
    status=0
    "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected refusal with no output from $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

"$derive" library-inventory-v1 "$pkg" "$pin" > "$claims"
[ "$(wc -c < "$claims")" -eq 3135 ]
"$issuer" issue-library-v1 "$pin" "$claims" > "$wire"
[ "$(wc -l < "$wire")" -eq 13 ]
"$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" > "$work/count"
grep -Fxq '13 pinned library proofs independently replayed.' "$work/count"
"$driver" lock "$pkg" > "$work/source.lock"
for mode in build build-checked; do
    "$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" "--$mode" > "$work/verified.c"
    "$driver" "$mode-locked" "$pkg" "$work/source.lock" > "$work/plain.c"
    cmp "$work/plain.c" "$work/verified.c"
    [ -s "$work/verified.c" ]
done

# A separately authenticated profile binds a different proof stream
# even when the source and ordered claims are identical.
sed 's|archive/1 archive-coverage-v151|archive/2 archive-coverage-v152|' "$pin" > "$work/second"
"$issuer" issue-library-v1 "$work/second" "$claims" > "$work/other"
"$derive" source-library-evidence-v1 "$pkg" "$work/second" "$work/other" > "$work/again"
cmp "$work/count" "$work/again"
reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/other" --build
reject "$derive" source-library-evidence-v1 "$pkg" "$work/second" "$wire" --build-checked
reject "$issuer" issue-v1 "$pin" "$claims"
reject "$derive" source-evidence-v1 "$pkg" "$pin" "$wire" --build
for edit in '1d' "\$d" '1p' '1s/identity/changed/' '1s/\[\[1\]\]/[[0]]/' 's/}$//'; do
    sed "$edit" "$wire" > "$work/bad"
    if cmp -s "$wire" "$work/bad"; then exit 1; fi
    reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$work/bad" --build
done
for edit in 's/ 13$/ 12/' 's/ 13$/ 013/' 's/sha256:./sha256:X/' 's/v151/v152/'; do
    sed "$edit" "$pin" > "$work/bad"
    reject "$derive" library-inventory-v1 "$pkg" "$work/bad"
    reject "$issuer" issue-library-v1 "$work/bad" "$claims"
    reject "$derive" source-library-evidence-v1 "$pkg" "$work/bad" "$wire" --build
done
cp "$claims" "$work/extra"
printf 'extra\000False\000' >> "$work/extra"
reject "$issuer" issue-library-v1 "$pin" "$work/extra"
cp "$pkg/Kamotsu.toml" "$work/manifest"
printf '\n# changed source log\n' >> "$pkg/Kamotsu.toml"
reject "$derive" library-inventory-v1 "$pkg" "$pin"
reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" --build-checked

# Use the authenticated false identity from source-archive-test.sh.
# Bind a unit witness to the actual false claim, including its new base
# and goal hash, so a stale digest cannot be the reason for rejection.
cp "$work/manifest" "$pkg/Kamotsu.toml"
echo 'pub fn identity(x: usize) -> usize { 0 }' > "$pkg/src/numbers.mkt"
echo 'pub fn identity(x: usize) -> usize ensures result == x;' > "$pkg/src/numbers.spec.mkt"
cat > "$pin" <<'FALSE'
makoto-source-archive/1 archive-coverage-v151 sha256:b4159d31f25fc908f5a76eeb9b68808706b0aaf7ee27a127bcd48023c65f1f74 sha256:1e00e7adc6857d83d554ad047358dd4e3523a82f78ace67aff3d1236b9268da1 1
FALSE
cat > "$wire" <<'UNIT'
{"base":"sha256:8d9e0da7a73e75751652f81e39f6f7eba9932c91e98f42b74e8a19b870e314c3","goal":"sha256:20652b473f2032f24817784b2bcc3205c28884a19106e2f87cb8d40be018812b","id":"numbers::identity#s0.postcondition.1","profile":"makoto-linear/4","translation":"direct","weights":[[1]]}
UNIT
"$derive" library-inventory-v1 "$pkg" "$pin" > "$claims"
reject "$issuer" issue-library-v1 "$pin" "$claims"
reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" --build
echo 'Replayed 13 library proofs, checked both translations and rejected false claims and crossed pins.'
