#!/bin/sh
# Directory handles, metadata and positioned reads in both compiler modes.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-dir.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main.mkt" <<'MK'
fn main() uses fs {
    assert os_mkdir(b"dir", 3) == 0;
    assert os_mkdir(b"dir", 3) < 0;
    assert os_mkdir(b"a\x00b", 3) < 0;
    assert os_open(b"dir", 3, 0) < 0;
    let h: i64 = os_open(b"dir", 3, 2);
    assert h > 0;
    let mut name: [u8; 128] = [0; 128];
    assert os_dir_next(h, &mut name) == 0;
    assert os_file_stat(h, &mut name) == 64;
    assert (name[1] & 240) == 64;
    assert os_read(h, &mut name, 0, 1) < 0;
    assert os_read_at(h, &mut name, 0, 1, 0) < 0;
    assert os_close(h) == 0;
    assert os_dir_next(h, &mut name) < 0;
    assert os_link(b"input", 5, b"dir/test", 8) == 0;
    assert os_link(b"input", 5, b"dir/test", 8) < 0;
    assert os_open(b"input", 5, 2) < 0;
    assert os_open(b"alias", 5, 2) < 0;
    let d: i64 = os_open(b"dir", 3, 2);
    let f: i64 = os_open(b"dir/test", 8, 0);
    assert f > 0 && d > 0 && d != f;
    assert os_dir_next(f, &mut name) < 0;
    assert os_dir_next(d, &mut name) == 4;
    assert name[0] == 116 && name[1] == 101 && name[2] == 115 && name[3] == 116;
    assert os_dir_next(d, &mut name) == 0;
    assert os_close(d) == 0;
    let mut small: [u8; 3] = [42; 3];
    let again: i64 = os_open(b"dir", 3, 2);
    assert again > 0 && os_dir_next(again, &mut small) < 0;
    assert os_close(again) == 0;
    assert os_file_stat(f, &mut small) < 0;
    assert small[0] == 42 && small[2] == 42;
    assert os_file_stat(f, &mut name) == 64;
    assert (name[1] & 240) == 128 && name[56] == 2;
    assert os_read(f, &mut small, 0, 1) == 1 && small[0] == 97;
    assert os_read_at(f, &mut small, 1, 2, 3) == 2;
    assert small[1] == 100 && small[2] == 101;
    assert os_read_at(f, &mut small, 2, 2, 0) < 0;
    assert os_read_at(f, &mut small, 0, 2, usize::MAX) < 0;
    assert os_read_at(f, &mut small, 0, 3, 8) == 0;
    assert os_read(f, &mut small, 0, 1) == 1 && small[0] == 98;
    assert os_close(f) == 0 && os_file_stat(f, &mut name) < 0;
}
MK
for tool do
    "$tool" < "$tmp/main.mkt" > "$tmp/program.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/program.c" -o "$tmp/program"
    work=$(mktemp -d "$tmp/run.XXXXXXXX")
    (cd "$work"; printf abcde > input; ln -s dir alias; "$tmp/program")
    while IFS= read -r bad; do
        status=0
        printf '%s\n' "$bad" | "$tool" > "$tmp/bad.c" 2> "$tmp/error" || status=$?
        [ "$status" = 1 ] || { echo "Unexpected status $status for $bad" >&2; exit 1; }
    done <<'MK'
fn main() uses io { let mut b = [0u8; 64]; let rc = os_file_stat(1, &mut b); }
fn main() uses env { let mut b = [0u8; 64]; let rc = os_dir_next(1, &mut b); }
fn main() uses fs { let rc = os_dir_next(1, b"path"); }
fn main() uses fs { let mut b = [0u8; 64]; let rc = os_read_at(1, &mut b, 0, 1); }
fn main() uses fs { let mut b = [0u8; 64]; let rc = os_read_at(1, &mut b, 0, 1, -1i64); }
fn main() uses io { let rc = os_mkdir(b"dir", 3); }
fn main() uses fs { let rc = os_link(b"dir", 3, b"dst"); }
fn os_file_stat() {} fn main() {}
MK
done
echo 'Directory, metadata, link and positioned read checks passed.'

