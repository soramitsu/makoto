#!/bin/sh
# Exercise the pinned Kasumi files library on disposable local data.
# The print output and status codes cover only deterministic host responses.
# The numbers of proofs, examples and tests are those of the libraries that
# libraries/sources.toml pins. An older hex, sha2 or zeroize gives others.
set -eu
regular=$1
checked=$2
package=$3
catalog=$4
umask 077
# The generated source contains absolute byte literals. Use an ASCII template.
tmp=$(mktemp -d /tmp/makoto-kasumi-files.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Kasumi files failed ($1)" >&2; exit 1; }
link() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        set -- "$@" "-I$OPENSSL_PREFIX/include" "-L$OPENSSL_PREFIX/lib" -lssl -lcrypto
    else
        # shellcheck disable=SC2046
        set -- "$@" $(pkg-config --cflags --libs openssl)
    fi
    "${CC:-cc}" "$tmp/client.c" "$@" -o "$tmp/program"
}
for sub in h2 hex kasumi_client kasumi_client/files kasumi_client/layout/aa_kc_pad kasumi_proto prost serde_json sha2 tokio tonic url uuid zeroize; do
    mkdir -p "$tmp/$sub"
    cp -R "$catalog/$sub/Kamotsu.toml" "$catalog/$sub/src" "$tmp/$sub/"
done
mkdir -p "$tmp/reader/src"
cat > "$tmp/reader/Kamotsu.toml" <<'TOML'
[package]
name = "reader"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
alloc = true
fs = true
net = true
time = true
thread = true
rand = true

[dependencies]
kasumi_client_files = { path = "../kasumi_client/files" }
zeroize = { path = "../zeroize" }
TOML
sed "s|DIR|$tmp/data|g" > "$tmp/reader/src/main.mkt" <<'MKT'
use kc_files::FileError;
use kc_files::read_file;

fn observe(path: &[u8], maximum: usize, private: bool) uses fs, alloc, io {
    let opened: Result<Vec<u8>, FileError> = read_file(&path, maximum, private);
    let mut data: Vec<u8> = match opened {
        Ok(bytes) => bytes,
        Err(e) => {
            print_uint(e.code as u64);
            print_str("/");
            print_uint(e.file as u64);
            print_str("/");
            print_int(e.errno);
            println();
            return;
        }
    };
    print_bytes(&data);
    println();
    let wipe: i64 = zeroize::bytes(&mut data);
    assert wipe == 0;
}

fn exact_read() uses fs, alloc, io {
    let exact: Result<Vec<u8>, FileError> = read_file(b"DIR/owner", 3, true);
    let mut data: Vec<u8> = match exact {
        Ok(bytes) => bytes,
        Err(e) => { print_str("unexpected error"); return; }
    };
    assert data.len() == 3 && data[0] == 65 && data[1] == 0 && data[2] == 90;
    let wiped: i64 = zeroize::bytes(&mut data);
    assert wiped == 0 && data[0] == 0 && data[2] == 0;
}

fn main() uses fs, alloc, io {
    // Repeated failures and successes must release the file handles.
    let mut i: usize = 0;
    while i < 132
        invariant i <= 132
        decreases 132 - i
    {
        let too_long: Result<Vec<u8>, FileError> = read_file(b"DIR/owner", 2, true);
        match too_long {
            Ok(_) => { assert false; }
            Err(e) => { assert e.code == kc_files::BYTE_LIMIT && e.file == kc_files::F_NONE && e.errno == 0; }
        }
        exact_read();
        i += 1;
    }
    observe(b"DIR/public", 8, false);
    observe(b"DIR/public", 8, true);
    observe(b"DIR/owner", 0, false);
    observe(b"DIR/empty", 1, true);
    observe(b"", 8, true);
    observe(b"relative", 8, false);
    observe(b"DIR/missing", 8, true);
    observe(b"DIR", 8, false);
    observe(b"DIR/owner\x00bad", 8, true);
    observe(b"DIR/link", 8, true);
    observe(b"DIR/link", 8, false);
}
MKT
"$package" source "$catalog/kasumi_client/files" > "$tmp/source"
"$package" lock "$tmp/reader" > "$tmp/lock"
"$package" locked "$tmp/reader" "$tmp/lock" > "$tmp/locked"
sed -n '/^#file /,$p' "$tmp/source" > "$tmp/original"
sed -n '/^#file /,$p' "$tmp/locked" > "$tmp/imported"
cmp "$tmp/original" "$tmp/imported" || fail "library sources"
[ "$(grep -c '^#file ' "$tmp/locked")" -eq 45 ] || fail modules
[ "$(grep -c '^#spec ' "$tmp/locked")" -eq 45 ] || fail specifications
[ "$(grep -c '^#proof ' "$tmp/locked")" -eq 7 ] || fail proofs
[ "$(grep -c '^example ' "$tmp/locked")" -eq 1048 ] || fail examples
[ "$(grep -c '^#\[test\]' "$tmp/locked")" -eq 22 ] || fail tests

mkdir "$tmp/data"
printf 'A\000Z' > "$tmp/data/owner"
printf 'sample' > "$tmp/data/public"
: > "$tmp/data/empty"
chmod 600 "$tmp/data/owner" "$tmp/data/empty"
chmod 644 "$tmp/data/public"
ln -s owner "$tmp/data/link"
case $(uname -s) in
    Darwin) loop=-62 ;;
    Linux) loop=-40 ;;
    *) fail "unknown ELOOP on this platform" ;;
esac
cat > "$tmp/expected" <<TEXT
sample
2/0/-13
3/0/0
3/0/0
1/0/0
1/0/0
2/0/-2
2/0/-22
2/0/-22
2/0/$loop
2/0/$loop
TEXT
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/client.c" || fail "client build $tool"
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 1048 ] || fail "checked example count"
    fi
    link
    "$tmp/program" > "$tmp/actual" || fail "read_file $tool"
    cmp "$tmp/expected" "$tmp/actual" || fail "outcomes $tool"
done
echo 'Kasumi passed 45 locked modules, 132 private read and refusal pairs, a public read and 10 filesystem refusals in both modes.'
