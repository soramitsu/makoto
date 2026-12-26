#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-old-io.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Legacy I/O regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/test.c" || fail "$1"
    cc -std=c11 -O1 -Werror=return-type "$tmp/test.c" -o "$tmp/test"
}
refuse() {
    rc=0
    printf '%s\n' "$1" | "$tool" > "$tmp/reject.c" 2> "$tmp/reject.log" || rc=$?
    [ "$rc" -eq 1 ] || fail "unexpected status $rc for $1"
}
reject_package() {
    rc=0
    "$package" "$@" > "$tmp/partial" 2> "$tmp/err" || rc=$?
    [ "$rc" -eq 1 ] && [ ! -s "$tmp/partial" ] || fail "$*"
}
zeros() { dd if=/dev/zero bs=1 count="$1" 2>/dev/null; }
byte() { printf '%b' "\\0$(printf '%03o' "$1")"; }

# Only an explicitly pinned 0.1 package with io may use the old effect.
app="$tmp/app"
mkdir -p "$app/src"
cat > "$tmp/manifest" <<'MANIFEST'
[package]
name = "legacy"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[capabilities]
io = true
MANIFEST
cp "$tmp/manifest" "$app/Kamotsu.toml"
cat > "$tmp/old" <<'MKT'
fn fetch(x: &mut [u8]) -> u8 uses io {
    let n = os_arg(1, &mut x);
    if n != 1 || x[0] != 65 { return 1; }
    let h = os_open(&x, 0, 0);
    if h < 0 { 0 } else { 2 }
}
fn main() -> u8 uses io { fetch(&mut scratch_bytes(8)) }
MKT
cp "$tmp/old" "$app/src/main.mkt"
"$package" lock "$app" > "$tmp/old.pin"
"$package" locked "$app" "$tmp/old.pin" > "$tmp/framed"
{ echo '#io01'; cat "$tmp/old"; } > "$tmp/manual"
cmp "$tmp/manual" "$tmp/framed"
sed 's/makoto = "0.1.0"/makoto = "0.2.0"/' "$tmp/manifest" > "$app/Kamotsu.toml"
reject_package locked "$app" "$tmp/old.pin"
"$package" source "$app" > "$tmp/modern"
cmp "$tmp/modern" "$tmp/old"
cp "$tmp/framed" "$app/src/main.mkt"
reject_package source "$app"
cp "$tmp/old" "$app/src/main.mkt"
sed 's/io = true/io = false/' "$tmp/manifest" > "$app/Kamotsu.toml"
reject_package source "$app"

cat > "$tmp/fresh" <<'MKT'
fn visit(first: &mut [u8], other: &mut [u8]) -> Option<usize> {
    assert first.len() == 11 && other.len() == 5;
    assert first[3] == 0 && other[3] == 0;
    first[3] = 32;
    other[3] = 16;
    assert first[3] == 32 && other[3] == 16;
    Some(first.len())
}
fn select(n: usize) -> u8 uses alloc {
    let size = if n == 1 {
        let v = visit(&mut scratch_bytes(11), &mut scratch_bytes(5usize));
        v
    } else {
        let assigned: Option<usize> = if n == 2 {
            let t = visit(&mut scratch_bytes(11), &mut scratch_bytes(5));
            t
        } else {
            if n == 3 { return 3; }
            None
        };
        assigned
    };
    let got = match size { Some(k) => k, None => { return 4; } };
    if got == 11 { 0 } else { 1 }
}
fn main() uses alloc {
    assert select(1) == 0 && select(2) == 0;
    assert select(3) == 3 && select(4) == 4;
}
MKT
worker='fn take(v: &mut [u8]) {}'
for tool in "$compiler" "$checked"; do
    build "$tmp/framed"
    "$tmp/test" A
    build "$tmp/fresh"
    "$tmp/test"
    refuse "$(cat "$tmp/modern")"
    refuse "$worker fn main() uses io { take(&mut scratch_bytes(8)); }"
    refuse "$worker fn main() { take(&mut scratch_bytes(8)); }"
    for cap in '' 0 -1 67108865 1u8 8u64 1,2 n; do
        refuse "$worker fn main() uses alloc { let n: usize = 8; take(&mut scratch_bytes($cap)); }"
    done
    refuse "$worker fn main() uses alloc { take(&scratch_bytes(8)); }"
    refuse 'fn take(v: &[u8]) {} fn main() uses alloc { take(&mut scratch_bytes(8)); }'
    refuse 'fn take(v: &mut [u32]) {} fn main() uses alloc { take(&mut scratch_bytes(8)); }'
    refuse 'fn scratch_bytes(n: usize) {} fn main() {}'
    refuse 'fn main() uses alloc, fs { let n = os_read(1, &mut scratch_bytes(8), 0, 8); }'
    refuse 'fn main() uses io { let mut x = [0u8; 8]; let n = os_arg(1, &mut x); }'
    refuse 'fn main() uses io { let n = os_close(1); }'
    refuse 'fn main() { let x: Option<usize> = if true { Some(1) } else { 2 }; }'
    refuse 'fn main() { let x: Option<usize> = if true { Some(1) } else { let y = Some(2usize); }; }'
    refuse 'fn main() { let x: Option<usize> = if true { let y = Some(2usize); y } else { y }; }'
    refuse 'fn main() { let x: Option<usize> = if false { Some(2u8) } else { None }; }'
done

# Build each complete, unchanged runner from its pinned package graph.
runner() {
    dir="$catalog/$1/conformance"
    "$package" lock "$dir" > "$tmp/pin"
    "$package" locked "$dir" "$tmp/pin" > "$tmp/input"
    [ "$(head -1 "$tmp/input")" = '#io01' ] || fail 'missing legacy frame'
    "$package" build-locked "$dir" "$tmp/pin" > "$tmp/locked.c"
    "$compiler" < "$tmp/input" > "$tmp/ordinary.c"
    cmp "$tmp/locked.c" "$tmp/ordinary.c"
}
# Each record starts with a mode, zero key and nonce, then little-endian
# associated-data and message lengths. Test regular files, including EOF.
request() {
    {
        byte "$1"
        zeros 44
        byte "$2"; zeros 1
        byte "$3"; zeros 3
        if [ "$2" -ne 0 ]; then printf ad; fi
        cat "$4"
    } > "$tmp/request"
}
run_record() {
    rm -f "$tmp/output"
    code=0
    "$tmp/test" "$tmp/request" "$tmp/output" || code=$?
    [ "$code" -eq "$1" ] || fail "expected record status $1, got $code"
    [ -f "$tmp/output" ] || fail 'missing output file'
    [ "$(wc -c < "$tmp/output")" -eq "$2" ] || fail 'output length'
}
runner chacha20poly1305
printf 'payload' > "$tmp/msg"
printf '\116\271\162\311\250\373\072\033\070\053\264\323\157\137\372\321' > "$tmp/empty-tag"
for tool in "$compiler" "$checked"; do
    build "$tmp/input"
    request 0 0 0 /dev/null
    run_record 0 16
    cmp "$tmp/empty-tag" "$tmp/output"
    code=0
    "$tmp/test" "$tmp/request" "$tmp/output" || code=$?
    [ "$code" -eq 1 ] || fail 'replaced existing output'
    cmp "$tmp/empty-tag" "$tmp/output"
    for mode in 0 4; do
        request "$mode" 2 7 "$tmp/msg"
        run_record 0 23
        mv "$tmp/output" "$tmp/sealed"
        if [ "$mode" = 0 ]; then open=3; else open=5; fi
        request "$open" 2 23 "$tmp/sealed"
        run_record 0 7
        cmp "$tmp/output" "$tmp/msg"
        request "$open" 0 23 "$tmp/sealed"
        run_record 3 0
    done
    request 1 0 7 "$tmp/msg"
    run_record 0 7
    mv "$tmp/output" "$tmp/encoded"
    request 1 0 7 "$tmp/encoded"
    run_record 0 7
    cmp "$tmp/output" "$tmp/msg"
    request 2 0 7 "$tmp/msg"
    run_record 0 16
    zeros 16 | cmp - "$tmp/output"
    request 9 0 7 "$tmp/msg"
    run_record 1 0
    request 0 0 8 "$tmp/msg"
    run_record 1 0
    request 0 0 6 "$tmp/msg"
    run_record 1 0
    zeros 50 > "$tmp/request"
    run_record 1 0
done

# Argon2id vectors checked independently using OpenSSL KDF, zero-valued
# 32-byte input and 55-byte salt, one iteration and one lane. 64 KiB takes
# the runner's large scratch path, while 8 KiB uses stack arrays.
runner argon2
argon_input() { byte "$1"; zeros 3; byte 1; zeros 3; byte 1; zeros 90; }
for tool in "$compiler" "$checked"; do
    build "$tmp/input"
    argon_input 8 | "$tmp/test" > "$tmp/out"
    printf '%s \n' '2 132 192 234 56 250 158 182 247 217 127 8 82 148 51 237 14 185 44 216 46 253 157 240 190 129 138 202 77 6 53 49' | cmp - "$tmp/out"
    argon_input 64 | "$tmp/test" > "$tmp/out"
    printf '%s \n' '226 115 208 23 153 131 243 226 88 178 115 230 22 5 140 194 168 187 209 249 174 163 79 154 190 237 235 157 231 29 165 161' | cmp - "$tmp/out"
    code=0
    argon_input 7 | "$tmp/test" > "$tmp/out" || code=$?
    [ "$code" -eq 2 ] && [ ! -s "$tmp/out" ] || fail 'invalid cost'
done
echo 'Legacy I/O passed for two locked conformance runners, scratch storage, Option branches and 0.2 effect isolation'
