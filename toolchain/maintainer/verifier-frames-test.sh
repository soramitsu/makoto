#!/bin/sh
# Extract the actual verifier functions before loan lifting, so the
# identity is independent of unrelated offsets in the full source.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-frame-scan.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
printf 'env = true\nfs = true\n' >> "$pkg/Kamotsu.toml"
sed 's/"io", "alloc"/"io", "alloc", "fs", "env"/' "$here/Kotowari.toml" > "$pkg/Kotowari.toml"
for name in bundle digest files; do
    cp "$here/tools/$name.mkt" "$here/tools/$name.spec.mkt" "$pkg/src/"
done
cp "$here/src/lex.mkt" "$here/src/lex.spec.mkt" "$pkg/src/"
{
    echo 'mod lex;'
    echo 'mod files;'
    echo 'mod digest;'
    echo 'mod bundle;'
    for name in bundle_at bundle_string bundle_end bundle_field bundle_digest bundle_hex; do echo "use bundle::$name;"; done
    echo 'use files::read_file;'
    for name in at ident skip next end; do echo "use lex::$name;"; done
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in index_frame frame_mark frame_part source_part extend_archive; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/derive.mkt"
    done
    echo 'fn main() {}'
} > "$work/group"
"$lift" < "$work/group" > "$pkg/src/main.mkt"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
# Every statement from the independently verified S0 native release.
test "${hash%% *}" = b64fd6c9a815d64779a17cc5678813724354fe39eccca5758a1c1e62883de0ab
for edit in '/if i >= marks.len() || marks.len() - i < 3/d' \
    's/if p <= start || p >= s.len()/if p >= s.len()/' \
    's/if p <= start || p >= s.len()/if p <= start/' \
    's/if stop <= key || stop >= s.len() || stop - key > 16777216/if stop <= key || stop >= s.len()/' \
    '/if start > s.len() { return false; }/d' \
    '/if marks.len() - i < 3/d' \
    '/if files >= s.len() || s\[files\] != 91/d' \
    's/stop <= key || stop > s.len() || stop - key <= 2/stop <= key + 2/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent: $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/bad"
    grep -Eq '^Cannot establish main::(frame_|source_part)' "$work/err"
done
# Exercise the checks on actual definitions as well as their bounds.
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn main() uses alloc, fs {
    let mut marks: Vec<u8> = vec_new();
    let mut out: Vec<u8> = vec_new();
    let src = b"// #file decoy\n#file real\nfn f() {}\n#spec real\n";
    let ok = index_frame(&src, &mut marks);
    assert ok && marks.len() == 6;
    assert frame_mark(&marks, 0) == 15;
    assert frame_mark(&marks, 3) == 36;
    assert frame_mark(&marks, 4) == 0;
    assert frame_mark(&marks, 6) == 0;
    assert frame_mark(&marks, usize::MAX) == 0;
    let valid = frame_part(&src, &marks, b"src/real.mkt", &mut out);
    assert valid && bytes_equal(&out, b"fn f() {}");
    let missing = frame_part(&src, &marks, b"src/decoy.mkt", &mut out);
    assert !missing;
    let truncated = frame_part(&src, &marks[0..2], b"src/main.mkt", &mut out);
    assert !truncated;
    let missing_byte = frame_part(&src, &marks[0..5], b"src/main.mkt", &mut out);
    assert !missing_byte;
    let zero = frame_part(&src, b"\x00\x00\x00", b"src/main.mkt", &mut out);
    assert !zero;
    let large = frame_part(&src, b"\xff\xff\xff", b"src/main.mkt", &mut out);
    assert !large;
    let repeated = frame_part(&src, b"\x00\x00\x0f\x00\x00\x0f", b"src/main.mkt", &mut out);
    assert !repeated;
    let inv = b"{\"sources\":{\"files\":[{\"digest\":\"sha256:fecfabdad10d4d687afc113dace9559cd9934ed5910e05d5dd722fdc0aeedcc0\",\"path\":\"src/main.mkt\"}]}}";
    let mut text: Vec<u8> = vec_new();
    let fresh = source_part(&inv, &marks, b"good", b"src/main.mkt", &mut text);
    assert fresh && bytes_equal(&text, b"fn main() {}\n");
    let mut changed: Vec<u8> = vec_new();
    let stale = source_part(&inv, &marks, b"bad-source", b"src/main.mkt", &mut changed);
    assert !stale;
    let mut empty: Vec<u8> = vec_new();
    let absent = source_part(b"{}", &marks, b"good", b"src/main.mkt", &mut empty);
    assert !absent;
    let mut short: Vec<u8> = vec_new();
    let malformed = source_part(b"{\"sources\":{\"files\":[{\"digest\":\"short\",\"path\":\"src/main.mkt\"}]}}", &marks, b"good", b"src/main.mkt", &mut short);
    assert !malformed;
}
MKT
sed -n '/^#file lex/,$p' "$work/source" >> "$work/run"
mkdir -p "$work/good/src" "$work/bad-source/src"
printf 'fn main() {}\n' > "$work/good/src/main.mkt"
printf 'fn main() { }\n' > "$work/bad-source/src/main.mkt"
for tool in makoto-seed makoto-checked; do
    "$bin/$tool" < "$work/run" > "$work/run.c"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/run.c" -o "$work/program"
    (cd "$work" && ./program)
done
echo 'Matched 1,133 frame and source statements, rejected eight removed guards and ran 17 assertions in both modes.'
