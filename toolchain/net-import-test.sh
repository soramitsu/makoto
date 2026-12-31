#!/bin/sh
# Port zero must be rejected locally, before any host lookup or connection.
set -eu
driver=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-net.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'EOF'
[package]
name = "stream_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
net = true
EOF
cat > "$tmp/src/main.mkt" <<'EOF'
use std::net::TcpStream;
fn attempt() -> i64 uses net {
    let stream: TcpStream = match std::net::connect(b"127.0.0.1", 0, 100) {
        Ok(ready) => ready,
        Err(e) => { return e; }
    };
    let closed: i64 = stream.close();
    closed
}
fn main() uses net {
    let code = attempt();
    assert code < 0;
}
EOF
"$driver" freeze "$tmp" "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
grep -q '^#file __std_net$' "$tmp/input"
"$driver" build-locked "$tmp" "$tmp/pin" > "$tmp/normal.c"
"$checked" < "$tmp/input" > "$tmp/checked.c"
examples=$(grep -c '^m_bool admitted=1;' "$tmp/checked.c" || :)
if [ "$examples" != 13 ]; then
    echo "Standard TCP client emitted $examples of 13 expected examples." >&2
    exit 1
fi
for mode in normal checked; do
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/$mode.c" -o "$tmp/program"
    "$tmp/program"
done
"${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/checked.c" -o "$tmp/test"
"$tmp/test"
for edit in 's/^fn attempt() -> i64 uses net/fn attempt() -> i64/' \
    's/^fn main() uses net/fn main()/' \
    's/let closed: i64 = stream.close();/& let second: i64 = stream.close();/' \
    's/let closed: i64 = stream.close();/let closed: i64 = stream.handle;/' \
    's/let closed: i64 = stream.close();/let alias = stream; &/'; do
    sed "$edit" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then exit 1; fi
    rc=0
    "$checked" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ]; then echo "unexpected status $rc for $edit" >&2; exit 1; fi
done
sed '/^net = true$/d' "$tmp/Kamotsu.toml" > "$tmp/revised"
mv "$tmp/revised" "$tmp/Kamotsu.toml"
if "$driver" locked "$tmp" "$tmp/pin" > "$tmp/no-cap" 2>&1; then exit 1; fi
if "$driver" freeze "$tmp" "$tmp/missing" > "$tmp/no-cap" 2>&1; then exit 1; fi
echo "Standard TCP client passed locked builds, $examples examples, five invalid clients and two capability controls."
