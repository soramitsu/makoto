#!/bin/sh
set -eu
regular=${1:?compiler}
checked=${2:?checked compiler}
src=${3:?pinned catalog}/iroha_fs/src
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-custody.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
{
    cat <<'MKT'
mod fs_custody;
fn main() {
    assert fs_custody::valid_name(b"block.log");
    assert !fs_custody::valid_name(b"LpT1.log");
    assert !fs_custody::valid_name(b"block.");
    assert fs_custody::valid_exact_path(b"/state/db");
    assert !fs_custody::valid_exact_path(b"/state//db");
    let mut out = [31u8; 8];
    let joined = fs_custody::join_path(b"/", b"block", &mut out);
    assert joined == 6 && out[0] == 47 && out[5] == 107;
    let failed = fs_custody::join_path(b"/state/db", b"block", &mut out);
    assert failed == 0 && out[0] == 47 && out[5] == 107 && out[6] == 31;
    assert fs_custody::crc32(b"123456789") == 0xcbf43926u32;
    let mut row: [u8; 12] = [0; 12];
    let header = fs_custody::put_record_header(b"abc", &mut row[0..8]);
    assert header;
    row[8] = 97;
    row[9] = 98;
    row[10] = 99;
    let recovered = fs_custody::recover_records(&row, 0, 12);
    assert recovered.records == 1 && recovered.valid_end == 11;
    row[10] = 42;
    let torn = fs_custody::recover_records(&row, 0, 12);
    assert torn.records == 0 && torn.valid_end == 0;
    let mut segment: [u8; 32] = [0; 32];
    let ok = fs_custody::put_journal_header(7, 1234, 5678, &mut segment);
    assert ok;
    let parsed = fs_custody::read_journal_header(&segment, 32);
    assert parsed.valid && parsed.sequence == 7;
    assert parsed.previous_end == 1234 && parsed.previous_crc == 5678;
    segment[0] = 0;
    let broken = fs_custody::read_journal_header(&segment, 32);
    assert !broken.valid;
}
MKT
    printf '\n#file fs_custody\n'
    cat "$src/fs_custody.mkt"
    printf '\n#spec fs_custody\n'
    cat "$src/fs_custody.spec.mkt"
} > "$tmp/input"
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/main.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/main.c" -o "$tmp/program"
    "$tmp/program"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/main.c" -o "$tmp/program"
    "$tmp/program"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/main.c")" -eq 20 ]
for edit in 's/valid_end: 4/valid_end: 0/' 's/valid: true, sequence: 0/valid: false, sequence: 0/'; do
    sed "$edit" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then exit 1; fi
    "$checked" < "$tmp/bad" > "$tmp/main.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/main.c" -o "$tmp/program"
    code=0
    "$tmp/program" 2> "$tmp/error" || code=$?
    [ "$code" = 101 ]
done
echo 'Iroha custody passed paths, torn records, journal headers, 20 proposals and two mutation traps.'
