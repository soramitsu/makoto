#!/bin/sh
# Run the actual table client without editing its source or writing a
# package lock to the working tree. Include both transitive modules.
set -eu
driver=$1
regular=$2
checked=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-collections.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cp "$here/../std/collections/tests/owned.mkt" "$tmp/src/main.mkt"
cat > "$tmp/Kamotsu.toml" <<'EOF'
[package]
name = "owned"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
EOF
"$driver" lock "$tmp" > "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/resolved"
"$driver" source "$tmp" > "$tmp/input"
cmp "$tmp/input" "$tmp/resolved"
[ "$(grep -c '^#file __std_collections$' "$tmp/input")" = 1 ]
[ "$(grep -c '^#file __std_string$' "$tmp/input")" = 1 ]
[ "$(grep -c '^example ' "$tmp/input")" = 21 ]
build() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- -fsanitize=address,undefined -fno-sanitize-recover=all "$@"
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/run"
    "$tmp/run"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/resolved" > "$tmp/program.c"
    build
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" = 21 ]
build -DMAKOTO_TEST
echo 'The locked collections client passed both modes and 21 linked examples.'
