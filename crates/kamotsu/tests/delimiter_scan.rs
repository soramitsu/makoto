//! A delimiter scan skips only in-range bytes that cannot take the early return.
mod common;

use makoto_cgen::{Mode, emit_c};
use makoto_front::{Options, check_package};
use std::{fs, process::Command};

const SEARCH: &str = r#"
fn find(data: &[u8], start: usize, end: usize, needle: u8) -> usize {
    let mut i = start;
    while i < end
        invariant start <= i <= end
        decreases end - i
    {
        let byte = data[i];
        if byte == needle { return i; }
        i += 1;
    }
    i
}
fn line(data: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < data.len()
        invariant start <= i <= data.len()
        decreases data.len() - i
    {
        let byte = data[i];
        i += 1;
        if byte == 10 { return i; }
    }
    i
}
fn main() {}"#;

fn compile_named<const N: usize>(
    source: &str,
    mode: Mode,
    names: [&str; N],
) -> (String, [usize; N]) {
    let p = check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "delimiters".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    let id = |name| p.fns.iter().position(|f| f.name.name == name).unwrap();
    (emit_c(&p, mode).unwrap(), names.map(id))
}

fn compile(source: &str, mode: Mode) -> (String, usize, usize) {
    let (c, [find, line]) = compile_named(source, mode, ["find", "line"]);
    (c, find, line)
}

#[test]
fn changed_predicates_or_loop_effects_keep_the_scalar_path() {
    for source in [
        SEARCH.replace("byte == needle", "byte == needle +% 1"),
        SEARCH.replace(
            "let byte = data[i];\n        if",
            "let byte = data[start];\n        if",
        ),
        SEARCH.replace(
            "return i; }\n        i += 1;",
            "return i; }\n        i += 2;",
        ),
        SEARCH.replace("if byte == needle", "i += 1; if byte == needle"),
        SEARCH
            .replace(
                "let mut i = start;\n    while i < end",
                "let mut delimiter = needle;\n    let mut i = start;\n    while i < end",
            )
            .replace(
                "if byte == needle",
                "delimiter = delimiter +% 1; if byte == delimiter",
            ),
    ] {
        let (c, _, _) = compile(&source, Mode::Release);
        // The unchanged literal line search still qualifies in each package.
        assert_eq!(c.matches("uint64_t delimiter =").count(), 1);
        assert!(!c.contains("uint8_t word_hit = 0;"));
    }
}

#[cfg(unix)]
#[test]
fn both_cursor_conventions_preserve_first_hit_and_checked_faults() {
    let dir = common::Dir::new("delimiter-scan");
    let host = r#"
int main(int argc, char **argv) {
    (void)argv;
    uint8_t small[] = {0, 1, 255};
    mk_slice_uint8_t tiny = {small, 3};
    if (argc > 1) return FIND(&tiny, 2, 37, 9) != 37;
    if (FIND(&tiny, 0, 37, 1) != 1) return 1;
    mk_slice_uint8_t empty = {NULL, 0};
    if (FIND(&empty, 0, 0, 0) != 0 || LINE(&empty, UINT64_MAX) != UINT64_MAX) return 2;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *buf = mmap(NULL, page * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED || mprotect(buf + page, page, PROT_READ | PROT_WRITE)) return 3;
    const uint8_t needles[] = {0, 1, 10, 127, 128, 254, 255};
    for (size_t n = 0; n <= 257; ++n) {
        // The last slice byte directly precedes an inaccessible page for every alignment.
        uint8_t *p = buf + page * 2 - n;
        mk_slice_uint8_t data = {p, n};
        for (size_t d = 0; d < sizeof needles; ++d) {
            uint8_t needle = needles[d];
            memset(p, needle ^ 1, n);
            for (size_t hit = 0; hit <= n; ++hit) {
                if (hit < n) p[hit] = needle;
                size_t starts[] = {0, 1, 7, 15, n, n + 1};
                for (size_t j = 0; j < sizeof starts / sizeof starts[0]; ++j) {
                    size_t start = starts[j];
                    size_t expected = start > n ? start : hit >= start ? hit : n;
                    if (FIND(&data, start, n, needle) != expected) return 4;
                    if (needle == 10 && LINE(&data, start) != expected + (expected < n)) return 5;
                }
                if (hit < n) p[hit] = needle ^ 1;
            }
        }
    }
    // Multiple matches across adjacent groups must return the earliest one in range.
    uint8_t *p = buf + page;
    mk_slice_uint8_t full = {p, page};
    memset(p, 7, page);
    p[31] = p[32] = p[64] = p[81] = p[page-1] = 10;
    if (FIND(&full, 33, 81, 10) != 64 || FIND(&full, 65, 81, 10) != 81 ||
        LINE(&full, 32) != 33 || LINE(&full, 82) != page) return 6;
    return munmap(buf, page * 3) != 0;
}"#;
    for mode in [Mode::Checked, Mode::Release] {
        let (c, find, line) = compile(SEARCH, mode);
        assert_eq!(c.matches("uint64_t delimiter =").count(), 2);
        let host = host
            .replace("FIND", &format!("mk_fn{find}"))
            .replace("LINE", &format!("mk_fn{line}"));
        let code = format!(
            "#define _GNU_SOURCE\n#define _DARWIN_C_SOURCE\n#include <sys/mman.h>\n#include <unistd.h>\n#define main package_main\n{c}\n#undef main\n{host}"
        );
        fs::write(dir.path().join("scan.c"), code).unwrap();
        let cc = Command::new("cc")
            .current_dir(dir.path())
            .args([
                "-std=c11",
                "-O2",
                "-fsanitize=address,undefined",
                "scan.c",
                "-o",
                "scan",
            ])
            .output()
            .unwrap();
        assert!(
            cc.status.success(),
            "{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let exe = dir.path().join("scan");
        let results = Command::new(&exe).output().unwrap();
        assert!(results.status.success(), "{results:?}");
        let outside = Command::new(exe).arg("out-of-range").output().unwrap();
        if mode == Mode::Checked {
            assert_eq!(outside.status.code(), Some(101));
            assert!(String::from_utf8_lossy(&outside.stderr).contains(".bounds."));
        } else {
            assert!(outside.status.success());
        }
    }
}

const MISMATCH: &str = r#"
fn find(data: &[u8], start: usize, end: usize, pad: u8) -> usize {
    let mut i = start;
    while i < end decreases end - i {
        if data[i] != pad { return i; }
        i += 1;
    }
    i
}
fn line(data: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < data.len() decreases data.len() - i {
        let byte = data[i];
        i += 1;
        if byte != 129 { return i; }
    }
    i
}
fn main() {}
"#;

#[test]
fn first_mismatch_requires_a_stable_byte_and_only_a_cursor_update() {
    for changed in [
        MISMATCH.replace("i += 1;", "i += 2;"),
        MISMATCH.replace("return i;", "let observed = data[start]; return i;"),
        MISMATCH.replace("data[i]", "data[start]"),
        MISMATCH.replace("i += 1;", "let touched = data[start]; i += 1;"),
    ] {
        assert!(
            !compile(&changed, Mode::Release)
                .0
                .contains("uint64_t delimiter =")
        );
    }
    let changing = MISMATCH
        .replace(
            "let mut i = start;",
            "let mut different = 0u8; let mut i = start;",
        )
        .replace(
            "if data[i] != pad",
            "different = different +% pad; if data[i] != different",
        );
    // The unchanged literal comparison in line still qualifies.
    assert_eq!(
        compile(&changing, Mode::Checked)
            .0
            .matches("uint64_t delimiter =")
            .count(),
        1
    );
}

#[cfg(unix)]
#[test]
fn mismatch_scans_preserve_byte_order_checked_faults_and_both_cursor_conventions() {
    let dir = common::Dir::new("first-mismatch-scan");
    let host = r#"
int main(int argc, char **argv) {
    uint8_t tiny[] = {129, 129, 129, 129, 129};
    mk_slice_uint8_t short_data = {tiny, 5}, empty = {NULL, 0};
    if (argc > 1) {
        if (argv[1][0] == 's') return FIND(&short_data, 8, 9, 129) != 9;
        return FIND(&short_data, 0, 65, 129) != 65;
    }
    if (FIND(&empty, 0, 0, 255) != 0 || LINE(&empty, UINT64_MAX) != UINT64_MAX) return 1;
    // An out-of-domain end still reaches every earlier valid early return.
    for (size_t at = 0; at < 5; ++at) {
        tiny[at] ^= 1;
        if (FIND(&short_data, 0, 65, 129) != at) return 2;
        tiny[at] ^= 1;
    }
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *guard = mmap(NULL, 3*page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (guard == MAP_FAILED || mprotect(guard+page, page, PROT_READ|PROT_WRITE)) return 3;
    const uint8_t pads[] = {0, 0x7f, 0x80, 129, 255};
    for (size_t n = 0; n <= 139; ++n) {
        // The first inaccessible byte is exactly one past the slice's end.
        uint8_t *p = guard+2*page-n;
        mk_slice_uint8_t d = {p,n};
        for (unsigned which=0; which<sizeof pads; ++which) {
            uint8_t pad=pads[which]; memset(p,pad,n);
            for (size_t hit=0; hit<=n; ++hit) {
                if (hit<n) p[hit] ^= (uint8_t)(1U << (hit&7));
                const size_t starts[] = {0,1,7,16,n,n+1};
                for (unsigned j=0;j<sizeof starts/sizeof starts[0];++j) {
                    size_t start=starts[j];
                    size_t want=start>n ? start : hit>=start ? hit : n;
                    if (FIND(&d,start,n,pad)!=want) return 4;
                    if (pad==129 && LINE(&d,start)!=want+(want<n)) return 5;
                }
                if (hit<n) p[hit]=pad;
            }
        }
    }
    return munmap(guard,3*page)!=0;
}
"#;
    let opposite = MISMATCH.replace(
        "if data[i] != pad { return i; }\n        i += 1;",
        "if data[i] == pad { i += 1; } else { return i; }",
    );
    for src in [MISMATCH, &opposite] {
        for mode in [Mode::Checked, Mode::Release] {
            let (c, find, line) = compile(src, mode);
            assert_eq!(c.matches("uint64_t delimiter =").count(), 2);
            let driver = host
                .replace("FIND", &format!("mk_fn{find}"))
                .replace("LINE", &format!("mk_fn{line}"));
            let path = dir.path().join("case.c");
            let exe = dir.path().join("case");
            fs::write(&path,format!("#define _GNU_SOURCE\n#define _DARWIN_C_SOURCE\n#include <sys/mman.h>\n#include <unistd.h>\n#define main package_main\n{c}\n#undef main\n{driver}")).unwrap();
            let cc = Command::new("cc")
                .args([
                    "-std=c11",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-fsanitize=address,undefined",
                ])
                .arg(&path)
                .arg("-o")
                .arg(&exe)
                .output()
                .unwrap();
            assert!(
                cc.status.success(),
                "{}",
                String::from_utf8_lossy(&cc.stderr)
            );
            let normal = Command::new(&exe).output().unwrap();
            assert!(normal.status.success(), "{normal:?}");
            for arg in ["past_end", "start_outside"] {
                let bad = Command::new(&exe).arg(arg).output().unwrap();
                if mode == Mode::Checked {
                    assert_eq!(bad.status.code(), Some(101), "{bad:?}");
                    let message = String::from_utf8_lossy(&bad.stderr);
                    assert!(
                        message.starts_with("main::find#s") && message.contains(".bounds.1"),
                        "{message}"
                    );
                } else {
                    assert!(bad.status.success(), "{bad:?}");
                }
            }
        }
    }
}

#[cfg(unix)]
fn check_native_scan(dir: &common::Dir, source: &str, mode: Mode, c: &str, host: &str) {
    let path = dir.path().join("typed.c");
    let exe = dir.path().join("typed");
    fs::write(&path,format!("#define _GNU_SOURCE\n#define _DARWIN_C_SOURCE\n#include <sys/mman.h>\n#include <unistd.h>\n#define main package_main\n{c}\n#undef main\n{host}")).unwrap();
    let cc = Command::new("cc")
        .args([
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
        ])
        .arg(&path)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let normal = Command::new(&exe).output().unwrap();
    assert!(normal.status.success(), "{mode:?} {normal:?}");
    let invalid = Command::new(&exe).arg("invalid").output().unwrap();
    if mode == Mode::Checked {
        let start = source.find("data[i]").unwrap();
        assert_eq!(invalid.status.code(), Some(101));
        assert!(
            String::from_utf8_lossy(&invalid.stderr)
                .ends_with(&format!(".bounds.1 src/main.mkt:{start}..{}\n", start + 7))
        );
    } else {
        assert!(invalid.status.success());
    }
}

#[cfg(unix)]
#[test]
fn integer_sentinel_scans_preserve_first_position_fault_site_and_page_boundaries() {
    const HOST: &str = r#"
int main(int argc, char **argv) {
    (void)argv;
    typedef WORD T;
    mk_slice_WORD empty = {NULL,0};
    if (FIND(&empty,0,0,11) != 0 || LINE(&empty,UINT64_MAX) != UINT64_MAX) return 1;
    T short_data[] = {9,10,11};
    mk_slice_WORD tiny = {short_data,3};
    if (FIND(&tiny,0,91,10) != 1) return 2;
    if (argc > 1) return FIND(&tiny,2,91,10) != 4;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *base = mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (base==MAP_FAILED || mprotect(base+page,page,PROT_READ|PROT_WRITE)) return 3;
    const unsigned bits = sizeof(T) * 8;
    const T needle = (T)UINT64_C(0x80112233fedcab11);
    for (size_t n=0; n<=125; ++n) {
        T *v = (T*)(base+2*page) - n;
        mk_slice_WORD data = {v,n};
        for (size_t hit=0; hit<=n; ++hit) {
            for (size_t j=0;j<n;++j) {
                v[j] = (j==hit || j==hit+9) ? needle : (T)(needle ^ (UINT64_C(1) << (j%bits)));
            }
            for (size_t start=0;start<=n+1;start+=3) {
                size_t want=start;
                while (want<n && v[want]!=needle) ++want;
                if (FIND(&data,start,n,needle) != want) return 4;
            }
            for (size_t j=0;j<n;++j) v[j]=(j==hit || j==hit+9) ? (T)(10 ^ (UINT64_C(1)<<(j%bits))) : (T)10;
            for (size_t start=0;start<=n+1;start+=3) {
                size_t want=start;
                while (want<n && v[want]==10) ++want;
                if (LINE(&data,start) != want+(want<n)) return 5;
            }
        }
    }
    return munmap(base,3*page)!=0;
}"#;
    let dir = common::Dir::new("typed-sentinel");
    for (ty, bits) in [
        ("u16", 16),
        ("i16", 16),
        ("u32", 32),
        ("i32", 32),
        ("u64", 64),
        ("i64", 64),
        ("usize", 64),
    ] {
        let source = SEARCH.replace("u8", ty).replace("byte == 10", "byte != 10");
        for mode in [Mode::Checked, Mode::Release] {
            let (c, find, line) = compile(&source, mode);
            assert_eq!(c.matches("uint8_t word_hit = 0;").count(), 2);
            let host = HOST
                .replace("WORD", &format!("uint{bits}_t"))
                .replace("FIND", &format!("mk_fn{find}"))
                .replace("LINE", &format!("mk_fn{line}"));
            check_native_scan(&dir, &source, mode, &c, &host);
        }
    }
}

#[test]
fn word_scan_requires_a_stable_comparison_and_only_cursor_effects() {
    let src = SEARCH
        .replace("u8", "u32")
        .replace("byte == needle", "byte < needle");
    for changed in [
        src.replace("byte < needle", "byte < needle +% 1"),
        src.replace(
            "let byte = data[i];\n        if",
            "let byte = data[start];\n        if",
        ),
        src.replace(
            "if byte < needle",
            "let observed = data[start]; if byte < needle",
        ),
        src.replace(
            "return i; }\n        i += 1;",
            "let observed = data[start]; return i; }\n        i += 1;",
        ),
        src.replace(
            "let mut i = start;\n    while i < end",
            "let mut key = needle; let mut i = start;\n    while i < end",
        )
        .replace("if byte < needle", "key = key +% 1; if byte < key"),
    ] {
        // Only the unchanged line routine qualifies.
        assert_eq!(
            compile(&changed, Mode::Checked)
                .0
                .matches("uint8_t word_hit = 0;")
                .count(),
            1
        );
    }
}

#[test]
fn signed_byte_searches_compare_full_bit_patterns_for_negative_needles() {
    let src = SEARCH
        .replace("u8", "i8")
        .replace("byte == 10", "byte == -7");
    let signed_order = src.replace("byte == -7", "byte < -7");
    assert_eq!(
        compile(&signed_order, Mode::Checked)
            .0
            .matches("uint64_t delimiter =")
            .count(),
        1
    );
    assert_eq!(
        compile(&signed_order, Mode::Checked)
            .0
            .matches("uint8_t word_hit = 0;")
            .count(),
        1
    );
    let host = r#"
int main(int argc, char **argv) {
    (void)argv;
    uint8_t data[257];
    memset(data, 0x79, sizeof data);
    mk_slice_uint8_t v = {data, sizeof data};
    for (size_t hit = 0; hit <= sizeof data; ++hit) {
        if (hit < sizeof data) data[hit] = 0xf9;
        uint64_t expected = hit + (hit < sizeof data);
        if (FIND(&v,0,sizeof data,0xf9) != hit || LINE(&v,0) != expected) return 1;
        if (hit < sizeof data) data[hit] = 0x79;
    }
    data[1] = 0xf9;
    v.len = 2;
    if (FIND(&v,0,80,0xf9) != 1) return 2;
    if (argc > 1) return FIND(&v,2,80,0xf9) != 3;
    return 0;
}"#;
    let dir = common::Dir::new("signed-byte-scan");
    for mode in [Mode::Checked, Mode::Release] {
        let (c, find, line) = compile(&src, mode);
        assert_eq!(c.matches("uint64_t delimiter =").count(), 2);
        let host = host
            .replace("FIND", &format!("mk_fn{find}"))
            .replace("LINE", &format!("mk_fn{line}"));
        let file = dir.path().join("signed.c");
        let exe = dir.path().join("signed");
        fs::write(
            &file,
            format!("#define main guest_main\n{c}\n#undef main\n{host}"),
        )
        .unwrap();
        assert!(
            Command::new("cc")
                .args(["-std=c11", "-O2", "-fsanitize=address,undefined"])
                .arg(&file)
                .arg("-o")
                .arg(&exe)
                .status()
                .unwrap()
                .success()
        );
        assert!(Command::new(&exe).status().unwrap().success());
        let bad = Command::new(&exe).arg("bad-range").output().unwrap();
        if mode == Mode::Checked {
            assert_eq!(bad.status.code(), Some(101));
            assert!(String::from_utf8_lossy(&bad.stderr).contains(".bounds.1"));
        } else {
            assert!(bad.status.success());
        }
    }
}

#[cfg(unix)]
#[test]
fn ordered_scans_match_scalar_results_with_guarded_pages_and_invalid_ends() {
    const SOURCE: &str = r#"
fn find(data: &[WORD], start: usize, end: usize, key: WORD) -> usize {
    let mut i = start;
    while i < end decreases end - i {
        if data[i] < key { return i; }
        i += 1;
    }
    i
}
fn line(data: &[WORD], start: usize) -> usize {
    let mut i = start;
    while i < data.len() decreases data.len() - i {
        let byte = data[i];
        i += 1;
        if MARKER <= byte { return i; }
    }
    i
}
fn any_greater(data: &[WORD], start: usize, end: usize, key: WORD) -> bool {
    let mut i = start;
    while i < end decreases end - i {
        if key >= data[i] { i += 1; } else { return true; }
    }
    false
}
fn first_at_most(data: &[WORD], start: usize, end: usize) -> usize {
    let mut i = start;
    while i < end decreases end - i {
        if data[i] > 10 { i += 1; } else { return i; }
    }
    i
}
fn main() {}"#;
    const HOST: &str = r#"
// Signed Makoto integers have an unsigned C storage type. Decode using the
// corresponding native integer type so the scalar oracle uses ordinary C comparisons.
static ORDER_T decode(WORD raw) {
    ORDER_T result;
    memcpy(&result, &raw, sizeof result);
    return result;
}
int main(int argc, char **argv) {
    (void)argv;
    WORD small[] = {20,30,40};
    mk_slice_WORD tiny = {small,3}, empty = {NULL,0};
    if (FIND(&empty,UINT64_MAX,0,0) != UINT64_MAX || LINE(&empty,0) != 0) return 1;
    if (FIND(&tiny,0,95,30) != 0 || !ANY(&tiny,0,95,25)) return 2;
    if (argc > 1) return FIND(&tiny,2,95,20) != 95;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *base = mmap(NULL,2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (base==MAP_FAILED || mprotect(base,page,PROT_READ|PROT_WRITE)) return 3;
    const WORD sign = (WORD)(UINT64_C(1) << (sizeof(WORD)*8-1));
    const WORD values[] = {0,1,9,10,11,sign-1,sign,sign+1,(WORD)-1,(WORD)-7};
    const size_t lengths[] = {0,1,7,15,16,17,31,32,33,63,64,65,129};
    for (size_t l=0;l<sizeof lengths / sizeof lengths[0];++l) {
        size_t n=lengths[l];
        WORD *p=(WORD*)(base+page)-n;
        mk_slice_WORD data={p,n};
        const size_t starts[]={0,1,13,n/2,n,n+1};
        const size_t hits[]={0,n/2,n ? n-1 : n,n};
        for (size_t a=0;a<sizeof values/sizeof values[0];++a)
        for (size_t h=0;h<sizeof hits/sizeof hits[0];++h) {
            for (size_t k=0;k<n;++k) p[k]=values[a];
            if (hits[h]<n) p[hits[h]]=~values[a];
            if (hits[h]+3<n) p[hits[h]+3]=~values[a];
            for (size_t j=0;j<sizeof starts/sizeof starts[0];++j) {
                size_t start=starts[j], line=start, end=j%2 ? n/2 : n, first=start;
                while (line<n && decode(p[line])<MARKER) ++line;
                while (first<end && decode(p[first])>10) ++first;
                if (LINE(&data,start)!=line+(line<n) || ATMOST(&data,start,end)!=first) return 4;
                for (size_t b=0;b<sizeof values/sizeof values[0];++b) {
                    size_t less=start, greater=start;
                    while (less<end && decode(p[less])>=decode(values[b])) ++less;
                    while (greater<end && decode(p[greater])<=decode(values[b])) ++greater;
                    if (FIND(&data,start,end,values[b])!=less ||
                        ANY(&data,start,end,values[b])!=(greater<end)) return 5;
                }
            }
        }
    }
    return munmap(base,2*page)!=0;
}"#;
    let dir = common::Dir::new("ordered-scan");
    for (ty, bits) in [
        ("u8", 8),
        ("i8", 8),
        ("u16", 16),
        ("i16", 16),
        ("u32", 32),
        ("i32", 32),
        ("u64", 64),
        ("i64", 64),
        ("usize", 64),
    ] {
        let signed = ty.starts_with('i');
        let marker = if signed { "-7" } else { "10" };
        let source = SOURCE.replace("WORD", ty).replace("MARKER", marker);
        for mode in [Mode::Checked, Mode::Release] {
            let (c, [find, line, any, at_most]) = compile_named(
                &source,
                mode,
                ["find", "line", "any_greater", "first_at_most"],
            );
            assert_eq!(
                c.matches("uint8_t word_hit = 0;").count(),
                4,
                "{ty} {mode:?}"
            );
            let host = HOST
                .replace("WORD", &format!("uint{bits}_t"))
                .replace(
                    "ORDER_T",
                    &format!("{}int{bits}_t", if signed { "" } else { "u" }),
                )
                .replace("MARKER", marker)
                .replace("FIND", &format!("mk_fn{find}"))
                .replace("LINE", &format!("mk_fn{line}"))
                .replace("ANY", &format!("mk_fn{any}"))
                .replace("ATMOST", &format!("mk_fn{at_most}"));
            check_native_scan(&dir, &source, mode, &c, &host);
        }
    }
}
