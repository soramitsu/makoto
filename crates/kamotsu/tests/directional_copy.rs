//! Compare directional traversal kernels with ordered stores and observe partial writes on faults.
mod common;

use makoto_cgen::{emit_c, Mode};
use makoto_front::{check_package, Options};
use std::process::Command;

const BACK: &str = r#"
fn back(data: &mut [u8], low: usize, high: usize, dst: usize, src: usize) -> usize {
    let mut i = high;
    while i > low invariant low <= i <= high decreases i - low {
        i -= 1;
        data[i + dst] = data[i + src];
    }
    i
}
"#;

const FRONT: &str = r#"
fn front(data: &mut [u8], low: usize, high: usize, dst: usize, src: usize) -> usize {
    let mut i = low;
    while i < high invariant low <= i <= high decreases high - i {
        data[i + dst] = data[i + src];
        i += 1;
    }
    i
}
"#;

fn generated(source: &str, mode: Mode) -> (String, Vec<String>) {
    let p = check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "moves".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    (
        emit_c(&p, mode).unwrap(),
        p.fns.iter().map(|f| f.name.name.clone()).collect(),
    )
}

fn compile_native(dir: &common::Dir, name: &str) {
    let cc = Command::new("cc")
        .current_dir(dir.path())
        .args([
            "-std=c11",
            "-O2",
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            "copy.c",
            "-o",
            name,
        ])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
}

#[test]
fn bulk_copy_preserves_each_order_on_shared_storage() {
    let source = format!(
        "{BACK}{FRONT}{}{}fn main() {{}}",
        BACK.replace("fn back(", "fn back32(").replace("u8", "u32"),
        FRONT
            .replace("fn front(", "fn front32(")
            .replace("u8", "u32"),
    );
    // Instrument the actual overlapping native move. Both directions use it exactly when
    // the source program observes the original bytes in its remaining iterations.
    const COUNTER: &str = "#include <string.h>\nstatic size_t moves;\nstatic void *observed_move(void *d, const void *s, size_t n) { ++moves; return memmove(d,s,n); }\n";
    const HOST: &str = r#"
#define EXERCISE(T,DESC,FWD,SLICE) do { \
    T data[41], expected[41]; SLICE bytes = {data, 41}; \
    for (size_t dst = 0; dst <= 5; ++dst) for (size_t src = 0; src <= 5; ++src) \
    for (size_t low = 0; low <= 4; ++low) for (size_t high = 0; high <= 36; ++high) { \
        size_t count = high > low ? high-low : 0; \
        for (int down = 0; down <= 1; ++down) { \
            for (size_t k = 0; k < 41; ++k) data[k] = expected[k] = (T)(0xaf1137u + k * 37u); \
            size_t i; \
            if (down) { for (i = high; i > low;) { --i; expected[dst+i] = expected[src+i]; } } \
            else { for (i = low; i < high; ++i) expected[dst+i] = expected[src+i]; } \
            moves = 0; \
            size_t stopped = down ? DESC(&bytes,low,high,dst,src) : FWD(&bytes,low,high,dst,src); \
            if (i != stopped || memcmp(data, expected, sizeof(data))) return 11; \
            size_t gap = dst > src ? dst-src : src-dst; \
            int safe_overlap = gap > 0 && gap < count && (down ? dst > src : dst < src); \
            if (moves != (size_t)safe_overlap) return 12; \
        } \
    } \
} while(0)

static uint8_t state[8] = {0,1,2,3,4,5,6,7};
static void report(void) { fwrite(state,1,sizeof(state),stdout); }
int main(int argc, char **argv) {
    if (argc > 1) {
        mk_slice_uint8_t data = {state,sizeof state};
        atexit(report);
        state[0] = 63;
        switch(argv[1][0]) {
        case 'd': BACK(&data,0,4,UINT64_MAX,0); break;
        case 'b': BACK(&data,0,8,0,2); break;
        case 'f': FRONT(&data,0,8,2,0); break;
        case 'r': FRONT(&data,0,8,0,2); break;
        }
        return 0;
    }
    EXERCISE(uint8_t, BACK, FRONT, mk_slice_uint8_t);
    EXERCISE(uint32_t, BACK32, FRONT32, mk_slice_uint32_t);
    mk_slice_uint8_t empty = {NULL,0};
    if (BACK(&empty,SIZE_MAX,SIZE_MAX,SIZE_MAX,SIZE_MAX) != SIZE_MAX) return 13;
    if (FRONT(&empty,1,0,SIZE_MAX,SIZE_MAX) != 1) return 14;
    return 0;
}"#;
    let dir = common::Dir::new("directional-copy");
    for mode in [Mode::Checked, Mode::Release] {
        let (c, names) = generated(&source, mode);
        for kernel in [
            "mk_bulk_copy8",
            "mk_bulk_backcopy8",
            "mk_bulk_copy32",
            "mk_bulk_backcopy32",
        ] {
            assert!(
                c.contains(&format!("&& {kernel}(")),
                "missing emitted {kernel}"
            );
        }
        let host = [
            ("BACK32", "back32"),
            ("FRONT32", "front32"),
            ("BACK", "back"),
            ("FRONT", "front"),
        ]
        .into_iter()
        .fold(HOST.to_owned(), |s, (key, name)| {
            s.replace(
                key,
                &format!("mk_fn{}", names.iter().position(|n| n == name).unwrap()),
            )
        });
        let optimized = c.replace("__builtin_memmove(", "observed_move(");
        let reference = optimized.replace("&& mk_bulk_", "&& 0 && mk_bulk_");
        for (name, body) in [("native", &optimized), ("scalar", &reference)] {
            std::fs::write(
                dir.path().join("copy.c"),
                format!("#define main package_main\n{COUNTER}\n{body}\n#undef main\n{host}"),
            )
            .unwrap();
            compile_native(&dir, name);
        }
        let native = dir.path().join("native");
        let exhaustive = Command::new(&native).output().unwrap();
        assert_eq!(exhaustive.status.code(), Some(0), "{exhaustive:?}");
        for (case, checked_status, expected) in [
            ("down-overflow", 102, [63, 1, 2, 3, 4, 5, 6, 7]),
            ("back-bounds", 101, [63, 1, 2, 3, 4, 5, 6, 7]),
            ("forward-dst", 101, [63, 1, 63, 1, 63, 1, 63, 1]),
            ("read-bounds", 101, [2, 3, 4, 5, 6, 7, 6, 7]),
        ] {
            let result = Command::new(&native).arg(case).output().unwrap();
            let scalar = Command::new(dir.path().join("scalar"))
                .arg(case)
                .output()
                .unwrap();
            assert_eq!(result, scalar, "{mode:?} {case}");
            if mode == Mode::Checked {
                assert_eq!(result.status.code(), Some(checked_status));
                assert_eq!(result.stdout, expected);
                assert!(String::from_utf8_lossy(&result.stderr).contains(
                    if checked_status == 101 {
                        ".bounds."
                    } else {
                        ".overflow."
                    }
                ));
            } else {
                assert!(result.status.success());
            }
        }
    }
}

#[test]
fn descending_copy_requires_a_matching_predecrement() {
    for source in [
        BACK.replace("i -= 1", "i -= 2"),
        BACK.replace("while i > low", "while i >= low"),
        BACK.replace(
            "i -= 1;\n        data[i + dst] = data[i + src];",
            "data[i + dst] = data[i + src]; i -= 1;",
        ),
        BACK.replace("i -= 1;", "i -= 1; i = low;"),
    ] {
        let source = format!("{source}\nfn main() {{}}");
        for mode in [Mode::Checked, Mode::Release] {
            assert!(
                !generated(&source, mode).0.contains("&& mk_bulk_backcopy"),
                "unexpected bulk copy for {source}"
            );
        }
    }
}

#[test]
fn descending_maps_and_fills_preserve_order_and_cursor() {
    let map = BACK
        .replace("fn back(", "fn map(")
        .replace("= data[i + src];", "= (data[i + src] +% 191u8) ^ 85u8;");
    let fill = BACK
        .replace("fn back(", "fn fill(")
        .replace("data: &mut [u8]", "data: &mut [u32]")
        .replace("src: usize", "value: u32")
        .replace("= data[i + src];", "= value;");
    let checked = BACK
        .replace("fn back(", "fn checked(")
        .replace("u8", "u16")
        .replace("= data[i + src];", "= data[i + src] + 1;");
    let source = format!("{map}{fill}{checked}fn main() {{}}");
    const HOST: &str = r#"
static uint16_t words[] = {7,65535,11,20};
static void dump(void) {
    for (size_t i=0; i<4; ++i) printf("%u ", (unsigned)words[i]);
}
int main(int argc, char **argv) {
    if (argc > 1) {
        mk_slice_uint16_t data = {words,4};
        atexit(dump);
        (void)CHECKED(&data,0,4,0,0);
        return 0;
    }
    for (size_t low=0; low<=4; ++low) for (size_t high=0; high<=8; ++high) {
        size_t n = high > low ? high-low : 0;
        for (size_t dst=0; dst<=8; ++dst) for (size_t src=0; src<=8; ++src) {
            uint8_t bytes[16], ref[16];
            for (size_t j=0; j<16; ++j) bytes[j]=ref[j]=(uint8_t)(243+17*j);
            mk_slice_uint8_t data = {bytes,16};
            size_t i=high;
            while(i>low) { --i; ref[dst+i] = (uint8_t)(ref[src+i]+191u) ^ 85u; }
            chunks=0;
            if (MAP(&data,low,high,dst,src)!=i || memcmp(bytes,ref,sizeof bytes)) return 1;
            size_t gap=dst>src?dst-src:src-dst;
            if (chunks!=(size_t)(n && (!gap || gap>=n))) return 2;
        }
        for (size_t dst=0; dst<=8; ++dst) {
            uint32_t words[16], ref[16], value=0x1234abcd;
            for (size_t j=0; j<16; ++j) words[j]=ref[j]=(uint32_t)j;
            mk_slice_uint32_t data={words,16};
            size_t i=high;
            while(i>low) { --i; ref[dst+i]=value; }
            chunks=0;
            if (FILL(&data,low,high,dst,value)!=i || memcmp(words,ref,sizeof words)) return 3;
            if (chunks!=(size_t)(n>0)) return 4;
        }
    }
    return 0;
}"#;
    let dir = common::Dir::new("descending-map-fill");
    for mode in [Mode::Checked, Mode::Release] {
        let (c, names) = generated(&source, mode);
        assert!(c.contains("&& mk_bulk_map8_"));
        assert!(c.contains("&& mk_bulk_fill32("));
        assert_eq!(c.contains("&& mk_bulk_map16_"), mode == Mode::Release);
        let mut body = String::from("#define main package_main\nstatic unsigned chunks;\n");
        for line in c.lines() {
            body.push_str(line);
            body.push('\n');
            if line.starts_with("static void mk_bulk_") && line.contains("_chunk(") {
                body.push_str("++chunks;\n");
            }
        }
        body.push_str("#undef main\n");
        let host = [("MAP", "map"), ("FILL", "fill"), ("CHECKED", "checked")]
            .into_iter()
            .fold(HOST.to_owned(), |s, (key, name)| {
                s.replace(
                    key,
                    &format!("mk_fn{}", names.iter().position(|n| n == name).unwrap()),
                )
            });
        body.push_str(&host);
        std::fs::write(dir.path().join("copy.c"), body).unwrap();
        compile_native(&dir, "map-fill");
        let exe = dir.path().join("map-fill");
        let valid = Command::new(&exe).output().unwrap();
        assert_eq!(valid.status.code(), Some(0), "{mode:?}: {valid:?}");
        let overflow = Command::new(&exe).arg("overflow").output().unwrap();
        if mode == Mode::Checked {
            assert_eq!(overflow.status.code(), Some(102));
            assert_eq!(overflow.stdout, b"7 65535 12 21 ");
            assert!(String::from_utf8_lossy(&overflow.stderr).contains(".overflow."));
        } else {
            assert!(overflow.status.success());
            assert_eq!(overflow.stdout, b"8 0 12 21 ");
        }
    }
}

#[test]
fn word_fills_use_bytes_only_for_large_repeated_byte_patterns() {
    let template = r#"fn fillBITS(data: &mut [uBITS], start: usize, end: usize, value: uBITS) -> usize {
        let mut i = start;
        while i < end invariant start <= i <= end decreases end - i {
            data[i] = value;
            i += 1;
        }
        i
    }"#;
    let source = [16, 32, 64]
        .map(|bits| template.replace("BITS", &bits.to_string()))
        .join("\n")
        + "\nfn main() {}";
    let observer = r#"#include <string.h>
static unsigned calls;
static void *observe_fill(void *dst, int byte, size_t n) {
    ++calls;
    return memset(dst, byte, n);
}"#;
    let exercise = r#"
    {
        uintBITS_t data[320];
        mk_slice_uintBITS_t view = {data, 320}, empty = {NULL, 0};
        size_t threshold = 512 / sizeof(data[0]);
        size_t counts[] = {0, 1, threshold - 1, threshold, threshold + 1, 300};
        for (size_t k = 0; k < sizeof(counts)/sizeof(counts[0]); ++k) {
            size_t n = counts[k], start = 3;
            for (unsigned byte = 0; byte < 256; ++byte) {
                uintBITS_t uniform;
                memset(&uniform, byte, sizeof uniform);
                for (unsigned change = 0; change < 2; ++change) {
                    uintBITS_t value = uniform ^ change;
                    for (size_t i=0; i<320; ++i) data[i] = (uintBITS_t)i;
                    calls=0;
                    if (FILL(&view, start, start+n, value) != start+n) return 1;
                    if (calls != (unsigned)(n >= threshold && !change)) return 2;
                    for (size_t i=0; i<320; ++i) {
                        if (data[i] != (i >= start && i < start+n ? value : (uintBITS_t)i)) return 3;
                    }
                }
            }
        }
        if (FILL(&empty, SIZE_MAX, 0, 0) != SIZE_MAX) return 4;
    }
"#;
    let dir = common::Dir::new("word-fill");
    for mode in [Mode::Release, Mode::Checked] {
        let (c, names) = generated(&source, mode);
        let fn_name = |bits: u32| {
            format!(
                "mk_fn{}",
                names
                    .iter()
                    .position(|n| n == &format!("fill{bits}"))
                    .unwrap()
            )
        };
        let checks = [16, 32, 64]
            .map(|bits| {
                exercise
                    .replace("BITS", &bits.to_string())
                    .replace("FILL", &fn_name(bits))
            })
            .join("\n");
        // The ordered fallback writes the in-bounds prefix before a checked
        // fault. Release normalization wraps the remaining two writes around.
        let fault = r#"
static uint32_t state[140];
static void prefix(void) {
    unsigned first = 0;
    while (first < 140 && state[first] == 0) ++first;
    for (unsigned i = first; i < 140; ++i) if (state[i] != 0xa5a5a5a5) _Exit(9);
    printf("%u %u", first, calls);
}
int main(int argc, char **argv) {
    (void)argv;
    if (argc > 1) {
        mk_slice_uint32_t view = {state, 140};
        atexit(prefix);
        FILL(&view, 2, 142, UINT32_C(0xa5a5a5a5));
        return 0;
    }
"#
        .replace("FILL", &fn_name(32));
        let unit = c.replace("__builtin_memset(", "observe_fill(");
        std::fs::write(dir.path().join("copy.c"),format!("#define main package_main\n{observer}\n{unit}\n#undef main\n{fault}{checks} return 0; }}")).unwrap();
        compile_native(&dir, "fill");
        let exe = dir.path().join("fill");
        let ok = Command::new(&exe).output().unwrap();
        assert!(ok.status.success(), "{ok:?}");
        let failed = Command::new(exe).arg("bounds").output().unwrap();
        if mode == Mode::Checked {
            assert_eq!(failed.status.code(), Some(101));
            assert_eq!(failed.stdout, b"2 0");
            assert!(String::from_utf8_lossy(&failed.stderr).contains(".bounds.1 src/main.mkt:"));
        } else {
            assert!(failed.status.success());
            assert_eq!(failed.stdout, b"0 0");
        }
    }
}
