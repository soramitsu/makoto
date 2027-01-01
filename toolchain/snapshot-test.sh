#!/bin/sh
# Check file identity, metadata and nonblocking host operations in fresh trees.
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-snapshot.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/main.mkt" <<'MKT'
fn stamp(h: i64, data: &mut [u8]) -> i64 uses fs {
    os_file_snapshot(h, &mut data)
}
fn word(data: &[u8], offset: usize) -> u64 {
    let mut n: u64 = 0;
    let mut i: usize = 8;
    while i > 0 decreases i {
        i -= 1;
        n = (n << 8) | (data[offset + i] as u64);
    }
    n
}
fn files() uses fs {
    let mut meta = [44u8; 66];
    let mut snap = [55u8; 66];
    let private = os_open(b"private", 7, 5);
    assert private > 0 && os_open(b"private", 7, 5) < 0;
    let sent = os_write(private, b"abc", 0, 3);
    assert sent == 3;
    let n = stamp(private, &mut snap[1..65]);
    assert n == 64 && snap[0] == 55 && snap[65] == 55;
    assert word(&snap, 25) == 3 && word(&snap, 17) == 1;
    assert word(&snap, 41) < 1000000000 && word(&snap, 57) < 1000000000;
    let got = os_file_stat(private, &mut meta);
    assert got == 64 && meta[64] == 44;
    let mut j: usize = 0;
    while j < 24 decreases 24usize - j {
        assert snap[j + 1] == meta[j + 40];
        j += 1;
    }
    let mut buf = [0u8; 8];
    let read = os_read_at(private, &mut buf, 0, 3, 0);
    assert read == 3 && buf[0] == 97 && buf[2] == 99;
    let short = stamp(private, &mut meta[1..64]);
    assert short < 0 && meta[64] == 44;
    assert os_close(private) == 0;
    let reopened = os_open(b"private", 7, 4);
    assert reopened > 0 && reopened != private && os_close(private) < 0;
    let stale = stamp(private, &mut snap);
    assert stale < 0 && snap[0] == 55;
    let one = os_read(reopened, &mut buf, 0, 1);
    assert one == 1 && buf[0] == 97;
    assert os_write(reopened, b"x", 0, 1) < 0 && os_close(reopened) == 0;
    assert os_open(b"public", 6, 4) < 0;
    let writer = os_open(b"created", 7, 1);
    assert writer > 0 && os_write(writer, b"12345", 0, 5) == 5;
    let flushed = stamp(writer, &mut snap);
    assert flushed == 64 && word(&snap, 24) == 5 && os_close(writer) == 0;
    let temp = os_tempfile();
    let empty = stamp(temp, &mut snap);
    assert empty == 64 && word(&snap, 24) == 0 && os_close(temp) == 0;
}
fn locks() uses fs {
    let a = os_open(b"lock", 4, 3);
    assert a > 0 && os_open(b"lock", 4, 3) < 0;
    let mut buf = [71u8; 64];
    let count = os_read(a, &mut buf, 0, 1);
    let got = os_read_at(a, &mut buf, 0, 1, 0);
    let changed = os_file_snapshot(a, &mut buf);
    assert changed < 0 && count < 0 && got < 0 && buf[0] == 71;
    assert os_write(a, b"x", 0, 1) < 0 && os_sync(a) < 0;
    let info = os_file_stat(a, &mut buf);
    assert info == 64 && os_close(a) == 0;
    let again = os_open(b"lock", 4, 3);
    assert again > 0 && os_close(again) == 0;
}
fn path_test(index: usize) uses fs, env {
    let mut name = [0u8; 4096];
    let n = os_arg(index, &mut name);
    assert n > 0;
    let len = n as usize;
    let file = os_open(&name, len, 6);
    let dir = os_open(&name, len, 7);
    let mut info = [7u8; 66];
    let short = os_path_stat(&name, len, &mut info[0..63]);
    assert short < 0 && info[0] == 7 && info[62] == 7;
    let rc = os_path_stat(&name, len, &mut info[1..65]);
    assert info[0] == 7 && info[65] == 7;
    if index <= 2 {
        let mut h: i64 = file;
        if index == 2 { h = dir; assert file < 0; } else { assert dir < 0; }
        assert h > 0 && rc == 64;
        let mut before = [9u8; 64];
        let kind = os_file_stat(h, &mut before);
        assert kind == 64;
        let mut i: usize = 0;
        while i < 64 decreases 64usize - i {
            assert before[i] == info[1+i];
            i += 1;
        }
        let snap = os_file_snapshot(h, &mut before);
        if index == 2 { assert snap < 0; } else { assert snap == 64; }
        assert os_close(h) == 0;
    } else {
        assert file < 0 && dir < 0;
        if index == 3 {
            assert rc == 64 && (info[2] & 240) == 16;
        } else {
            assert rc < 0 && info[1] == 7 && info[64] == 7;
        }
    }
}
fn main() uses fs, env {
    files();
    locks();
    let root = os_open(b"/", 1, 7);
    assert root > 0 && os_close(root) == 0;
    assert os_open(b"/", 1, 6) < 0;
    let mut test: usize = 1;
    while test <= 10 decreases 11usize - test {
        path_test(test);
        test += 1;
    }
}
MKT
reject() {
    code=0
    printf '%s\n' "$1" | "$tool" > "$work/bad.c" 2> "$work/bad.log" || code=$?
    [ "$code" -eq 1 ] || { echo "expected rejection of $1" >&2; exit 1; }
}
for tool in "$seed" "$checked"; do
    "$tool" < "$work/main.mkt" > "$work/main.c"
    cc -std=c11 -O1 -Werror=return-type "$work/main.c" -o "$work/run"
    (
        cd "$work"
        dir=$(mktemp -d ./case.XXXXXXXX)
        cd "$dir"
        root=$(pwd -P)
        mkdir nested
        printf abc > nested/input
        printf x > public
        chmod 0644 public
        ln -s nested/input alias
        ln -s nested link
        mkfifo pipe
        ../run "$root/nested/input" "$root/nested" "$root/pipe" "$root/alias" \
            "$root/link/input" "$root/./nested" "$root/nested/../public" \
            "$root/nested/" "$root//public" public
    )
    local_buf='let mut x = [7u8; 64];'
    reject "fn main() { $local_buf let n = os_file_snapshot(1, &mut x); }"
    reject "fn main() uses env { $local_buf let n = os_path_stat(b\"/x\", 2, &mut x); }"
    reject "fn main() uses fs { $local_buf let n = os_file_snapshot(1, &x); }"
    reject "fn main() uses fs { $local_buf let n = os_file_snapshot(1usize, &mut x); }"
    reject "fn main() uses fs { $local_buf let n = os_file_snapshot(1, &mut x, 64); }"
    reject "fn main() uses fs { $local_buf let n = os_path_stat(b\"/x\", &mut x); }"
    reject "fn main() uses fs { $local_buf let n = os_path_stat(b\"/x\", 2, &x); }"
    reject "fn main() uses fs { $local_buf let n = os_path_stat(&x, 2, &mut x); }"
    reject "fn f() uses fs { $local_buf let n = os_file_snapshot(1, &mut x); } fn main(){f();}"
    reject 'fn os_path_stat(){} fn main(){}'
    reject 'fn os_file_snapshot(){} fn main(){}'
done
echo 'File metadata, lock handles, canonical paths and 11 compiler refusals passed in both modes.'
