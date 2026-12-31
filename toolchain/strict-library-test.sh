#!/bin/sh
# The implementation can call either direct supplier. The contracts and
# proofs see only the supplier with the explicit public edge.
set -eu
driver=${1:?expected a package driver}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-private-deps.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
p=$tmp/client
mkdir -p "$p/src"
cat > "$tmp/manifest" <<'TOML'
[package]
name = "client"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
[library]
modules = ["answer"]
[dependencies]
hidden = { path = "hidden" }
visible = { path = "visible", visibility = "public" }
TOML
for name in hidden visible; do
    mkdir -p "$p/$name/src"
    cat > "$p/$name/Kamotsu.toml" <<TOML
[package]
name = "$name"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[library]
modules = ["${name}_api"]
TOML
    echo 'pub fn value() -> usize { 21 }' > "$p/$name/src/${name}_api.mkt"
    cat > "$p/$name/src/${name}_api.spec.mkt" <<'MKT'
pub fn value() -> usize ensures result == 21;
pub spec fn expected() -> usize { 21 }
MKT
done
body=$p/src/answer.mkt
spec=$p/src/answer.spec.mkt
proof=$p/src/answer.proof.mkt
reset_sources() {
    cp "$tmp/manifest" "$p/Kamotsu.toml"
    cat > "$body" <<'MKT'
pub fn total() -> usize { hidden_api::value() + visible_api::value() }
pub fn pair() -> [u8; 2] { [1u8,2u8] }
MKT
    cat > "$spec" <<'MKT'
// hidden_api::expected() is comment text.
pub fn total() -> usize ensures result == visible_api::expected() + 21;
example total() == 42;
pub fn pair() -> [u8; 2] ensures result[1] == 2;
example pair() == [1,2];
MKT
    cat > "$proof" <<'MKT'
spec fn identical(x: usize) -> usize { x }
lemma identity(x: usize) ensures identical(x) == x {}
MKT
}
refuse() {
    rc=0
    "$driver" "$@" > "$tmp/out" 2> "$tmp/error" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$tmp/out" ] || ! grep -q 'makoto-package:' "$tmp/error"; then
        echo "Expected refusal for $reason in $1" >&2
        exit 1
    fi
}
reset_sources
"$driver" lock "$p" > "$tmp/key"
"$driver" locked "$p" "$tmp/key" > "$tmp/input"
"$driver" source "$p" | cmp - "$tmp/input"
grep -Fxq '#proof answer' "$tmp/input"
grep -Fxq 'spec fn identical(x: usize) -> usize { x }' "$tmp/input"
for mode in build build-checked; do
    "$driver" "$mode-locked" "$p" "$tmp/key" > "$tmp/code.c"
    "$driver" "$mode" "$p" | cmp - "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/code.c" -o "$tmp/app"
    "$tmp/app"
done
cp "$body" "$tmp/body"
for reason in import signature companion spec_import proof type body_contract swap removed array_size array_type truncated hidden_model malformed_model; do
    reset_sources
    case $reason in
        import) echo 'use hidden_api::value;' >> "$body" ;;
        signature) echo 'pub fn take(a: hidden_api::Tag) -> usize { 1 }' >> "$body" ;;
        companion) echo 'pub fn total() -> usize ensures result == hidden_api::expected() + 21;' > "$spec" ;;
        spec_import) echo 'use hidden_api::expected;' >> "$spec" ;;
        proof) echo 'lemma correct() ensures hidden_api::expected() == 21 {}' > "$proof" ;;
        type) echo 'type Hidden = hidden_api::Tag;' >> "$spec" ;;
        body_contract) echo 'pub fn total() -> usize ensures result == hidden_api::expected() + 21 { 42 }' > "$body" ;;
        swap) sed '/^hidden =/s/ }/, visibility = "public" }/; /^visible =/s/, visibility = "public"//' "$tmp/manifest" > "$p/Kamotsu.toml" ;;
        removed) sed '/^visible =/d' "$tmp/manifest" > "$p/Kamotsu.toml" ;;
        array_size) sed 's/; 2]/; hidden_api::WIDTH]/' "$tmp/body" > "$body" ;;
        array_type) sed 's/\[u8;/[hidden_api::Tag;/' "$tmp/body" > "$body" ;;
        truncated) sed 's/; 2]/; 2/' "$tmp/body" > "$body" ;;
        hidden_model) echo 'spec fn private_value() -> usize { hidden_api::expected() }' > "$proof" ;;
        malformed_model) echo 'spec fn incomplete;' > "$proof" ;;
    esac
    refuse lock "$p"
    refuse source "$p"
    refuse locked "$p" "$tmp/key"
    refuse build-locked "$p" "$tmp/key"
    refuse build-checked-locked "$p" "$tmp/key"
done
reset_sources
"$driver" lock "$p" | cmp - "$tmp/key"
echo 'A mixed-visibility library passed both locked builds and 14 private dependency checks.'
