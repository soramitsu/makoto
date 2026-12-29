#!/bin/sh
# Private lemmas exported by a binary's main.proof.mkt stay in its root.
set -eu
ulimit -c 0
driver=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-root-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
p=$tmp/client
mkdir -p "$p/src"
cat > "$p/Kamotsu.toml" <<'TOML'
[package]
name = "root_proof"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
TOML
main=$p/src/main.mkt
proof=$p/src/main.proof.mkt
echo 'fn main() { proof { upper(4); } }' > "$tmp/main"
cat > "$tmp/proof" <<'MKT'
lemma lower(n: int) requires n >= 0 ensures n >= 0 { assert n >= 0; }
lemma upper(n: int) requires n >= 0 ensures n >= 0 { lower(n); }
MKT
refuse() {
    rc=0
    "$driver" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ]; then echo "Expected rejection for $edit in $1" >&2; exit 1; fi
    case $1 in
        build|build-checked) grep -q 'unsupported or invalid' "$tmp/err" ;;
        *) test ! -s "$tmp/out" && grep -q 'makoto-package:' "$tmp/err" ;;
    esac
}
compile() {
    "$driver" "$mode-locked" "$p" "$tmp/pin" > "$tmp/main.c"
    "$driver" "$mode" "$p" | cmp - "$tmp/main.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/main.c" -o "$tmp/app"
}
for layout in single group; do
    cp "$tmp/main" "$main"
    if [ "$layout" = group ]; then
        { echo 'mod side;'; cat "$tmp/main"; } > "$main"
        echo 'pub fn pick() -> u8 { 4 }' > "$p/src/side.mkt"
        echo 'pub fn pick() -> u8 ensures result == 4; example pick() == 4; example pick() != 5;' > "$p/src/side.spec.mkt"
    fi
    cp "$tmp/proof" "$proof"
    "$driver" lock "$p" > "$tmp/pin"
    "$driver" locked "$p" "$tmp/pin" > "$tmp/input"
    "$driver" source "$p" | cmp - "$tmp/input"
    grep -Fxq '#proof main' "$tmp/input"
    for mode in build build-checked; do
        compile
        "$tmp/app"
    done
    edit=false
    sed 's/assert n >= 0/assert n > 4/' "$tmp/proof" > "$proof"
    refuse locked "$p" "$tmp/pin"
    "$driver" lock "$p" > "$tmp/pin"
    for mode in build build-checked; do
        compile
        rc=0
        "$tmp/app" > "$tmp/out" 2> "$tmp/err" || rc=$?
        test "$rc" = 101
        grep -q 'Makoto runtime check failed' "$tmp/err"
    done
done
for edit in '1s/^/pub /' '2s/^/pub /' '1s/^/mod side; /' '1s/^/use side::pick; /' '1s/^/#spec side /' '1s/lower(n:/lower[/' 'd'; do
    sed "$edit" "$tmp/proof" > "$proof"
    refuse lock "$p"
    refuse source "$p"
done
for edit in '1p' 's/lemma upper/lemma main/' 's/lower(n);/lower(true);/' 's/lower(n);/unknown(n);/'; do
    sed "$edit" "$tmp/proof" > "$proof"
    refuse build "$p"
    refuse build-checked "$p"
done
cp "$tmp/proof" "$proof"
edit=outside
echo 'pub fn pick() -> u8 { proof { upper(4); } 4 }' > "$p/src/side.mkt"
refuse build "$p"
refuse build-checked "$p"
echo 'Binary proof companions passed four locked builds, four traps and 12 refusals.'
