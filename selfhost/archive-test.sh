#!/bin/sh
# Exercise the aggregate archive limit on each path independently.
# A framed record has no proof authority until bound and established.
set -eu
seed=${1:?path to makoto-seed}
claims=${2:?path to makoto-claims}
derive=${3:?path to makoto-derive}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

# Probe the same read_statements implementation as claims verify. A
# normal package input of the same size must still exceed 16 MiB.
for mod in statement witness files; do
    cp "$here/tools/$mod.mkt" "$here/tools/$mod.spec.mkt" "$tmp/"
done
cat > "$tmp/main.mkt" <<'MKT'
mod statement;
mod witness;
mod files;
use statement::read_statements;
use files::argument;
use files::read_file;
fn main() -> u8 uses env, fs, alloc, io {
    let mut path: Vec<u8> = vec_new();
    let mut ordinary: Vec<u8> = vec_new();
    let mut statements: Vec<u8> = vec_new();
    if !argument(1, &mut path) { return 2; }
    if read_file(&path, &mut ordinary) { return 2; }
    if !read_statements(&path, &mut statements) { return 1; }
    print_uint(statements.len() as u64);
    return 0;
}
MKT
sh "$here/input.sh" "$tmp" statement witness files > "$tmp/reader.input"
"$seed" < "$tmp/reader.input" > "$tmp/reader.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/reader.c" -o "$tmp/reader"

# Each id and statement occupies exactly 262144 bytes including both
# separators. The first record leaves one byte for the definitions NUL.
records() {
    awk -v extra="$1" -v count="$2" 'BEGIN {
        spaces = " "
        for (i = 0; i < 18; i++) spaces = spaces spaces
        printf "{\"definitions\":\"\",\"goals\":["
        for (i = 0; i < count; i++) {
            n = i == 0 ? 262138 + extra : 262139
            printf "%s[\"%03d\",[],[],[],\"%s\",[]]", i ? "," : "", i, substr(spaces, 1, n)
        }
        printf "]}"
    }'
}
records 0 512 | "$claims" extract > "$tmp/archive"
[ "$(wc -c < "$tmp/archive")" -eq 134217728 ]
[ "$("$tmp/reader" "$tmp/archive")" = 134217728 ]
records 1 512 | "$claims" extract > "$tmp/archive"
[ "$("$tmp/reader" "$tmp/archive")" = 134217729 ]
records 0 768 | "$claims" extract > "$tmp/archive"
[ "$(wc -c < "$tmp/archive")" -eq 201326592 ]
[ "$("$tmp/reader" "$tmp/archive")" = 201326592 ]
printf '\000' >> "$tmp/archive"
rc=0
"$tmp/reader" "$tmp/archive" > "$tmp/result" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/result" ] || exit 1
rc=0
records 1 768 | "$claims" extract > "$tmp/archive" 2> "$tmp/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/archive" ] || exit 1

# Reuse the 800-assertion function from derive-test.sh. Each module
# fits in 32 MiB. Six cross 128 MiB and nine exceed 192 MiB.
frame() {
    count=$1
    shift
    {
        for unit do printf 'mod %s;\n' "$unit"; done
        printf 'fn main() {}\n'
        for unit do
            printf '\n#file %s\npub fn tiny(source_value_for_testing: usize) {\n' "$unit"
            awk -v n="$count" 'BEGIN{for (i=0;i<n;i++) print "    assert source_value_for_testing == source_value_for_testing;"}'
            printf '}\n\n#spec %s\npub fn tiny(source_value_for_testing: usize);\n' "$unit"
        done
    } > "$tmp/frame"
}
frame 800 a b c
"$derive" inventory "$tmp/frame" > "$tmp/archive"
[ "$(wc -c < "$tmp/archive")" -eq 70345248 ]
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < "$tmp/archive")
else
    digest=$(shasum -a 256 < "$tmp/archive")
fi
[ "${digest%% *}" = a1de7598f9b4215d63ecc1de7043290a527a6acaadbf529143074d5448d2bd3a ]
[ "$("$tmp/reader" "$tmp/archive")" = 70345248 ]
frame 800 a b c d e f
"$derive" inventory "$tmp/frame" > "$tmp/archive"
bytes=$(wc -c < "$tmp/archive" | tr -d ' ')
[ "$bytes" -gt 134217728 ] && [ "$bytes" -lt 201326592 ] || exit 1
[ "$("$tmp/reader" "$tmp/archive")" = "$bytes" ]
frame 800 a b c d e f g h i
rc=0
"$derive" inventory "$tmp/frame" > "$tmp/archive" 2> "$tmp/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$tmp/archive" ] || exit 1
echo 'Statement archives passed extraction, reading and generation up to 192 MiB and refused oversized inputs.'
