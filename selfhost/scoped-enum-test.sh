#!/bin/sh
# Bind an enum to its declaring module before allowing constructor paths.
set -eu
driver=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-variant-owner.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
p=$tmp/client
dep=$p/palette
mkdir -p "$p/src" "$dep/src"
cat > "$p/Kamotsu.toml" <<'TOML'
[package]
name = "client"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
[dependencies]
palette = { path = "palette" }
TOML
cat > "$tmp/library" <<'TOML'
[package]
name = "palette"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
[library]
modules = ["colors", "render"]
TOML
echo 'fn main() { assert render::value() == 7; }' > "$p/src/main.mkt"
cat > "$tmp/colors" <<'MKT'
pub enum Shade { Dark, Light }
pub fn make() -> Shade;
MKT
echo 'pub fn make() -> Shade { Shade::Light }' > "$dep/src/colors.mkt"
cat > "$tmp/contract" <<'MKT'
use colors::Shade;
pub fn value() -> u8 ensures result == 7;
MKT
cat > "$tmp/body" <<'MKT'
// pub enum Shadow { Dark, Light }
pub fn value() -> u8 {
    let x = colors::make();
    match x { Shade::Light => 7, Shade::Dark => 0, }
}
MKT
reset_sources() {
    cp "$tmp/library" "$dep/Kamotsu.toml"
    cp "$tmp/colors" "$dep/src/colors.spec.mkt"
    cp "$tmp/contract" "$dep/src/render.spec.mkt"
    cp "$tmp/body" "$dep/src/render.mkt"
}
reset_sources
"$driver" lock "$p" > "$tmp/pin"
"$driver" locked "$p" "$tmp/pin" > "$tmp/input"
"$driver" source "$p" | cmp - "$tmp/input"
grep -Fq 'Shade::Light => 7' "$tmp/input"
for mode in build build-checked; do
    "$driver" "$mode-locked" "$p" "$tmp/pin" > "$tmp/code.c"
    "$driver" "$mode" "$p" | cmp - "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/app"
    "$tmp/app"
done
refuse() {
    rc=0
    "$driver" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && test ! -s "$tmp/out" && grep -q 'makoto-package:' "$tmp/err" || {
        echo "Expected refusal for $edit in $1" >&2
        exit 1
    }
}
for edit in import owner comment nested private missing collision variant_import; do
    reset_sources
    case $edit in
        import) sed '1d' "$tmp/contract" > "$dep/src/render.spec.mkt" ;;
        owner) sed 's/colors::/render::/' "$tmp/contract" > "$dep/src/render.spec.mkt" ;;
        comment) sed 's/Shade::/Shadow::/' "$tmp/body" > "$dep/src/render.mkt" ;;
        nested) sed 's/Shade::Light/Shade::Light::item/' "$tmp/body" > "$dep/src/render.mkt" ;;
        private) sed 's/pub enum/enum/' "$tmp/colors" > "$dep/src/colors.spec.mkt" ;;
        missing) sed 's/Shade::/other::/' "$tmp/body" > "$dep/src/render.mkt" ;;
        collision)
            sed 's/"render"/"render","Shade"/' "$tmp/library" > "$dep/Kamotsu.toml"
            echo 'pub fn marker() {}' > "$dep/src/Shade.mkt" ;;
        variant_import) { echo 'use Shade::Light;'; cat "$tmp/body"; } > "$dep/src/render.mkt" ;;
    esac
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/pin"
done
echo 'Scoped enums passed both locked builds and eight owner refusals.'
