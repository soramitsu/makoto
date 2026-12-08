//! Two-stream comparisons preserve the first reached return or fault.
mod common;
use makoto_cgen::{Mode, emit_c};
use makoto_front::{Options, check_package};
use std::{fs, process::Command};

const SOURCE: &str = r#"
struct Span { start: usize }
fn compare(left: &[u8], right: &[u8], span: Span, start: usize, end: usize) -> usize {
    let mut i = start;
    while i < end
        decreases end - i
    {
        if left[span.start + i] != right[i] { return 777; }
        i += 1;
    }
    i
}
fn main() {}
"#;

fn compile(source: &str, mode: Mode) -> (String, usize) {
    let p = check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "compare".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    let id = p.fns.iter().position(|f| f.name.name == "compare").unwrap();
    (emit_c(&p, mode).unwrap(), id)
}

#[test]
fn changed_index_predicate_effect_or_return_keeps_the_source_loop() {
    for source in [
        SOURCE.replace("right[i]", "right[start]"),
        SOURCE.replace("!= right", "< right"),
        SOURCE.replace("return 777", "return start"),
        SOURCE.replace("i += 1", "i += 2"),
        SOURCE.replace("i += 1", "let copied = left[0]; i += 1"),
    ] {
        let (c, _) = compile(&source, Mode::Release);
        assert!(!c.contains("uint64_t different ="), "{source}");
    }
}

#[test]
fn groups_and_invalid_spans_follow_the_scalar_comparison() {
    let dir = common::Dir::new("slice-comparisons");
    let host = r#"
int main(int argc, char **argv) {
    uint8_t storage[320] = {0}, other[260] = {0};
    mk_slice_uint8_t a = {storage, sizeof storage}, b = {other, sizeof other};
    if (argc > 1) {
        a.len = 3;
        // Early return on the first byte precedes a later invalid index.
        storage[0] = 1;
        if (COMPARE(&a, &b, (mk_s0){0}, 0, 32) != 777) return 1;
        storage[0] = 0;
        if (argv[1][0] == 'o')
            return COMPARE(&a, &b, (mk_s0){UINT64_MAX}, 1, 3) != 3;
        return COMPARE(&a, &b, (mk_s0){0}, 0, 32) != 32;
    }
    mk_slice_uint8_t empty = {NULL, 0};
    if (COMPARE(&empty, &empty, (mk_s0){UINT64_MAX}, 9, 8) != 9) return 2;
    for (size_t n = 1; n <= 257; n++) {
        for (size_t off = 0; off <= 2; off++) {
            a.len = n + off; b.len = n;
            for (size_t hit = 0; hit <= n; hit++) {
                if (hit < n) other[hit] = 1;
                const size_t starts[] = {0, 1, 7, 17, n};
                for (size_t j = 0; j < sizeof starts/sizeof starts[0]; ++j) {
                    size_t i = starts[j], expected = i > n ? i : (hit < n && hit >= i ? 777 : n);
                    if (COMPARE(&a, &b, (mk_s0){off}, i, n) != expected) return 3;
                }
                if (hit < n) other[hit] = 0;
            }
        }
    }
    return 0;
}
"#;
    for mode in [Mode::Checked, Mode::Release] {
        let (c, id) = compile(SOURCE, mode);
        assert!(c.contains("uint64_t different ="));
        let host = host.replace("COMPARE", &format!("mk_fn{id}"));
        let path = dir.path().join("case.c");
        fs::write(
            &path,
            format!("#define main package_main\n{c}\n#undef main\n{host}"),
        )
        .unwrap();
        let exe = dir.path().join("case");
        let build = Command::new("cc")
            .args(["-std=c11", "-O2", "-fsanitize=address,undefined"])
            .arg(&path)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let clean = Command::new(&exe).output().unwrap();
        assert!(clean.status.success(), "{clean:?}");
        for (arg, class, status) in [("bounds", ".bounds.", 101), ("overflow", ".overflow.", 102)] {
            let fault = Command::new(&exe).arg(arg).output().unwrap();
            if mode == Mode::Checked {
                assert_eq!(fault.status.code(), Some(status), "{fault:?}");
                assert!(String::from_utf8_lossy(&fault.stderr).contains(class));
            } else {
                assert!(fault.status.success(), "{fault:?}");
            }
        }
    }
}

#[cfg(unix)]
#[test]
fn typed_groups_return_first_difference_and_preserve_offset_fault_order() {
    const HOST: &str = r#"
static uint8_t *guarded(size_t page) {
    uint8_t *p=mmap(NULL,3*page,PROT_NONE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
    return p!=MAP_FAILED && !mprotect(p+page,page,PROT_READ|PROT_WRITE) ? p : NULL;
}
int main(int argc, char **argv) {
    typedef WORD T;
    T sm[]={1,2,3,4}, other[]={1,3,3,4};
    mk_slice_WORD a={sm,2}, b={other,2}, empty={NULL,0};
    if (argc > 1) {
        switch(argv[1][0]) {
            case 'l': a.len=1; break;
            case 'r': b.len=1; break;
            case 'o': return CALL(&a,&b,(mk_s0){UINT64_MAX},1,3)!=EXPECTED(1,3);
        }
        return CALL(&a,&b,(mk_s0){0},0,4)!=EXPECTED(1,4);
    }
    // An earlier difference must return before a later invalid subscript.
    if (CALL(&a,&b,(mk_s0){0},0,64)!=EXPECTED(1,64)) return 1;
    if (CALL(&empty,&empty,(mk_s0){UINT64_MAX},9,8)!=9) return 2;
    size_t pg=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *g1=guarded(pg), *g2=guarded(pg);
    if (!g1 || !g2) return 3;
    for(size_t n=0;n<=95;++n) {
        for(size_t offset=0;offset<=2;++offset) {
            T *x=(T*)(g1+2*pg)-n-offset;
            T *y=(T*)(g2+2*pg)-n;
            mk_slice_WORD xx={x,n+offset}, yy={y,n};
            for(size_t j=0;j<n;++j) x[j+offset]=y[j]=(T)(UINT64_C(0xabf0416e892a3567)+j);
            for(size_t hit=0;hit<=n;++hit) {
                size_t hit2=hit+11;
                if(hit<n)y[hit]^=(T)(UINT64_C(1)<<(hit%(8*sizeof(T))));
                if(hit2<n)y[hit2]^=(T)(UINT64_C(1)<<(hit2%(8*sizeof(T))));
                size_t starts[]={0,1,7,15,33,n,n+1};
                for(size_t k=0;k<sizeof starts/sizeof starts[0];++k) {
                    size_t i=starts[k],want=i;
                    while(want<n && x[offset+want]==y[want])++want;
                    if(CALL(&xx,&yy,(mk_s0){offset},i,n)!=EXPECTED(want,n))return 4;
                }
                if(hit<n)y[hit]=x[offset+hit];
                if(hit2<n)y[hit2]=x[offset+hit2];
            }
        }
    }
    a.len=b.len=4;
    // Both streams may refer to the same storage at the foreign interface.
    if(CALL(&a,&a,(mk_s0){0},0,4)!=4) return 5;
    if(CALL(&a,&a,(mk_s0){1},0,3)!=EXPECTED(0,3)) return 6;
    return munmap(g1,3*pg) || munmap(g2,3*pg);
}"#;
    let dir = common::Dir::new("typed-slice-comparison");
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
        for constant in [false, true] {
            let src = SOURCE.replace("u8", ty).replace(
                "return 777",
                if constant { "return 777" } else { "return i" },
            );
            for mode in [Mode::Checked, Mode::Release] {
                let (c, id) = compile(&src, mode);
                assert!(c.contains("uint64_t different = 0;"));
                let host = HOST
                    .replace("WORD", &format!("uint{bits}_t"))
                    .replace("CALL", &format!("mk_fn{id}"));
                let expected = if constant { "((i)<(n)?777:(i))" } else { "(i)" };
                let path = dir.path().join("span.c");
                let exe = dir.path().join("span");
                fs::write(&path,format!("#define _GNU_SOURCE\n#define _DARWIN_C_SOURCE\n#include <sys/mman.h>\n#include <unistd.h>\n#define main pkg_main\n{c}\n#undef main\n#define EXPECTED(i,n) {expected}\n{host}")).unwrap();
                let build = Command::new("cc")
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
                    build.status.success(),
                    "{}",
                    String::from_utf8_lossy(&build.stderr)
                );
                assert!(
                    Command::new(&exe).status().unwrap().success(),
                    "{ty} {mode:?} {constant}"
                );
                for (arg, what, code, expr) in [
                    ("l", "bounds", 101, "left[span.start + i]"),
                    ("r", "bounds", 101, "right[i]"),
                    ("o", "overflow", 102, "span.start + i"),
                ] {
                    let bad = Command::new(&exe).arg(arg).output().unwrap();
                    if mode == Mode::Checked {
                        let start = src.find(expr).unwrap();
                        assert_eq!(bad.status.code(), Some(code), "{ty} {arg}");
                        assert!(String::from_utf8_lossy(&bad.stderr).ends_with(&format!(
                            ".{what}.1 src/main.mkt:{start}..{}\n",
                            start + expr.len()
                        )));
                    } else {
                        assert!(bad.status.success(), "{ty} {arg} {constant}: {bad:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn fixed_and_dynamic_word_streams_compare_from_nonzero_offsets() {
    let source = SOURCE
        .replace("left: &[u8]", "left: &[i32; 65]")
        .replace("right: &[u8]", "right: &[i32]")
        .replace("return 777", "return i");
    let dir = common::Dir::new("fixed-word-span");
    for mode in [Mode::Checked, Mode::Release] {
        let (unit, id) = compile(&source, mode);
        assert!(unit.contains("if (different) break;"));
        let driver = r#"
int main(void) {
    mk_a65_uint32_t a = {0};
    uint32_t samples[64];
    mk_slice_uint32_t b = {samples,64};
    for (size_t j=0;j<64;++j) a.data[j+1]=samples[j]=UINT32_C(0x80000100)+(uint32_t)j;
    if (CALL(&a,&b,(mk_s0){1},1,64)!=64) return 1;
    for (size_t j=1;j<64;++j) {
        samples[j]^=UINT32_C(0x80000000);
        if (CALL(&a,&b,(mk_s0){1},1,64)!=j) return 2;
        samples[j]^=UINT32_C(0x80000000);
    }
    return 0;
}"#
        .replace("CALL", &format!("mk_fn{id}"));
        let path = dir.path().join("fixed.c");
        let exe = dir.path().join("fixed");
        fs::write(
            &path,
            format!("#define main package_main\n{unit}\n#undef main\n{driver}"),
        )
        .unwrap();
        assert!(
            Command::new("cc")
                .args([
                    "-std=c11",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-fsanitize=address,undefined"
                ])
                .arg(&path)
                .arg("-o")
                .arg(&exe)
                .status()
                .unwrap()
                .success()
        );
        assert!(Command::new(&exe).status().unwrap().success());
    }
}
