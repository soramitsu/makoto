#!/bin/sh
# Offline integration of an independently implemented locale decision
# library. Only copy into a fresh fixture. The consumer paths stay intact.
set -eu
export LC_ALL=C
if [ "$#" != 2 ]; then
    echo "usage: $0 EXPORTED_LIBRARIES NEW_DIRECTORY" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$1" && pwd -P)
parent=$(CDPATH='' cd "$(dirname "$2")" && pwd -P)
out=$parent/$(basename "$2")
case "$out/" in
    "$root/"*|"$here/locale/"*) echo 'Choose an output directory outside the sources.' >&2; exit 2 ;;
esac
bin=${BIN:-target/toolchain}
pkg=$bin/makoto-package
compiler=${MAKOTO_SEED:-$bin/makoto-seed}

# Pin this implementation independently from the three original inputs.
# All four checks precede any copy, including the test harness.
check_tree() {
    [ ! -L "$1" ] && [ -d "$1" ] || exit 1
    "$pkg" verify-tree "$1" "$2" > /dev/null
}
check_tree "$here/locale" e8118614b125835540ac552b767df9e4aecf34ac692922caafee8540abf8cd36
check_tree "$root/url" 3208c30e7f22d0833d823868dc2f737f2184f3e6e13bb8003d1f9184c54c2edf
check_tree "$root/language_tags" 7b796f110e4460d466dcd37b32a7e5343ebc5cdb9b95a005f4269a6c9fa87a9a
check_tree "$root/serde_urlencoded" 1efcf73680432b7c42eabb8dee00aa4942184d9a2b4699b219b93e437efc8959
mkdir "$out"
libs=$out/makoto/libraries
peer=$out/niue-payments/niue-makoto
mkdir -p "$libs" "$peer"
for name in url language_tags serde_urlencoded; do
    mkdir "$libs/$name"
    cp "$root/$name/Kamotsu.toml" "$libs/$name/"
    cp -R "$root/$name/src" "$libs/$name/"
done

# The absent sibling must be a hard error even before compilation.
status=0
"$pkg" lock "$libs/serde_urlencoded" > "$out/absent.lock" 2> "$out/absent.log" || status=$?
if [ "$status" != 1 ] || [ -s "$out/absent.lock" ]; then
    echo 'Expected refusal without a locale package.' >&2
    exit 1
fi
cp -R "$here/locale" "$peer/"
pin=e72442ef230b1a96217dbcf4902ac8e0d0aa2db93c80e39535f892133c46db97
"$pkg" freeze "$libs/serde_urlencoded" "$out/alternative.lock"
[ "$(cat "$out/alternative.lock")" = "makoto-seed/1 sha256:$pin" ]
"$pkg" locked "$libs/serde_urlencoded" "$out/alternative.lock" > "$out/alternative.input"

# Compile the language consumer itself unchanged, with both dependencies.
# The full consumer has additional form and text processing modules.
app=$libs/language_demo
mkdir "$app" "$app/src"
cp "$libs/serde_urlencoded/src/ue_language.mkt" "$libs/serde_urlencoded/src/ue_language.spec.mkt" "$app/src/"
cat > "$app/Kamotsu.toml" <<'TOML'
[package]
name = "language_demo"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[dependencies]
language_tags = { path = "../language_tags" }
niue_locale = { path = "../../../niue-payments/niue-makoto/locale" }
TOML
cat > "$app/src/main.mkt" <<'MKT'
mod ue_language;
use locale::Language;

fn main() {
    assert ue_language::gateway_language(b"ja;q=0.9, niu;q=0.9") == Language::Japanese;
    assert ue_language::gateway_language(b"de, niu-NU;q=0.001, ja;q=0") == Language::Niuean;
    assert ue_language::gateway_language(b"en;q=0, *;q=0.9, ja;q=0.1") == Language::English;
    assert ue_language::gateway_language(b"de, niu;q=0, ja;q=0") == Language::English;
    assert ue_language::gateway_language(b"niu;q=0.999, JA-jp") == Language::Japanese;
    assert ue_language::fi_language(0, b"ja;q=0.8, niu;q=0.8") == Language::Japanese;
    assert ue_language::fi_language(0, b"en;q=0, *;q=0.9, ja;q=0.1") == Language::Niuean;
    assert ue_language::fi_language(0, b"en;q=0, niu;q=0, *;q=0.9") == Language::Japanese;
    assert ue_language::fi_language(0, b"ja;q=0, ja;q=0.8, niu;q=0.6") == Language::Japanese;
    assert ue_language::fi_language(0, b"zh, *;q=0.1") == Language::English;
    assert ue_language::fi_language(0, b"") == Language::English;
    assert ue_language::fi_language(0, b"ja\x01") == Language::English;
    assert ue_language::fi_language(2, b"ja\x01") == Language::Niuean;
    assert ue_language::fi_language(3, b"en") == Language::Japanese;
    assert ue_language::fi_language(255, b"niu") == Language::Niuean;
    assert ue_language::selected_tag(b" JA-jp ") == 3;
    assert ue_language::selected_tag(b"niu-") == 0;
}
MKT
"$pkg" freeze "$app" "$out/demo.lock"
"$pkg" locked "$app" "$out/demo.lock" > "$out/demo.input"
"$compiler" < "$out/demo.input" > "$out/demo.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$out/demo.c" -o "$out/demo"
"$out/demo"
echo 'Alternative locale closure locked. 17 language checks passed.'
