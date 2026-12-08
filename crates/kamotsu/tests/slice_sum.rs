//! Widening an unsigned reduction preserves every scalar sum and fault site.
mod common;
use makoto_cgen::{Mode, emit_c};
use makoto_front::{Options, check_package};
use std::{fs, process::Command};

const SOURCE: &str = r#"
fn sum(data: &[u8], start: usize, end: usize, seed: u64) -> u64 {
    let mut total = seed;
    let mut i = start;
    while i < end
        decreases end - i
    {
        total += data[i] as u64;
        i += 1;
    }
    total
}
fn main() {}
"#;

fn compile(source: &str, mode: Mode) -> (String, usize) {
    let p = check_package(
        &[("src/main.mkt", source.as_bytes())],
        &Options {
            package: "sums".into(),
            granted: None,
        },
    )
    .unwrap()
    .program;
    let id = p.fns.iter().position(|f| f.name.name == "sum").unwrap();
    (emit_c(&p, mode).unwrap(), id)
}

#[test]
fn only_pure_contiguous_widening_reductions_qualify() {
    for src in [
        SOURCE.replace("data[i]", "data[start]"),
        SOURCE.replace("total += data[i] as u64", "total -= data[i] as u64"),
        SOURCE.replace("total += data[i] as u64", "total += data[i] as u64 + 1"),
        SOURCE.replace("i += 1", "i += 2"),
        SOURCE.replace("i += 1", "let unused = data[start]; i += 1"),
    ] {
        assert!(!compile(&src, Mode::Checked).0.contains("partial_sum"));
    }
    for bits in [8, 16, 32] {
        let src = SOURCE.replace("&[u8]", &format!("&[u{bits}]"));
        assert!(compile(&src, Mode::Checked).0.contains("partial_sum"));
        assert_eq!(
            compile(&src, Mode::Release).0.contains("partial_sum"),
            bits != 32
        );
    }
}

#[test]
fn empty_tail_wrap_and_fault_order_follow_scalar_execution() {
    let dir = common::Dir::new("widening-sum");
    let probe = r#"
int main(int argc, char **argv) {
    uint8_t values[258];
    mk_slice_uint8_t data={values,sizeof values};
    for (unsigned i=0;i<sizeof values;++i) values[i]=(uint8_t)(37*i+41);
    if (argc>1) {
        const int bounds=argv[1][0]=='b', group=argv[1][0]=='g';
        uint64_t seed;
        if (group) {
            for (unsigned i=0;i<sizeof values;++i) values[i]=1;
            seed=UINT64_MAX-199;
        } else {
            data.len=3; values[0]=values[1]=values[2]=1;
            seed=bounds?UINT64_MAX-3:UINT64_MAX;
        }
        unsigned end=group?258:20;
        return SUM(&data,0,end,seed)!=(uint64_t)(seed+end);
    }
    mk_slice_uint8_t empty={NULL,0};
    if (SUM(&empty,0,0,UINT64_MAX)!=UINT64_MAX) return 1;
    for (size_t n=0;n<=257;++n) {
        for (size_t offset=0;offset<2;++offset) {
            mk_slice_uint8_t d={values+offset,n};
            const size_t starts[]={0,1,7,127,n,n+1};
            for (unsigned k=0;k<sizeof starts/sizeof starts[0];++k) {
                size_t start=starts[k]; uint64_t expected=0;
                for (size_t i=start;i<n;++i) expected+=d.data[i];
                if (SUM(&d,start,n,31)!=expected+31 || SUM(&d,start,n,UINT64_MAX-expected)!=UINT64_MAX) return 2;
            }
        }
    }
    return 0;
}
"#;
    for mode in [Mode::Checked, Mode::Release] {
        for wrapping in [false, true] {
            let src = if wrapping {
                SOURCE.replace(
                    "total += data[i] as u64",
                    "total = total +% (data[i] as u64)",
                )
            } else {
                SOURCE.into()
            };
            let (c, id) = compile(&src, mode);
            assert!(c.contains("partial_sum"));
            let path = dir.path().join("sum.c");
            let exe = dir.path().join("sum");
            fs::write(
                &path,
                format!(
                    "#define main package_main\n{c}\n#undef main\n{}",
                    probe.replace("SUM(", &format!("mk_fn{id}("))
                ),
            )
            .unwrap();
            let build = Command::new("cc")
                .args(["-O2", "-std=c11", "-fsanitize=address,undefined"])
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
            let pass = Command::new(&exe).output().unwrap();
            assert!(pass.status.success(), "{pass:?}");
            for (arg, code) in [("bounds", 101), ("ordered", 102), ("group", 102)] {
                // Off-domain release inputs use the emitter's normalized
                // subscript and unsigned arithmetic. Checked mode must fault in order.
                let run = Command::new(&exe).arg(arg).output().unwrap();
                let expected = if mode == Mode::Release || (wrapping && arg == "group") {
                    0
                } else if wrapping {
                    101
                } else {
                    code
                };
                assert_eq!(run.status.code(), Some(expected), "{arg}: {run:?}");
                if expected != 0 {
                    assert!(
                        String::from_utf8_lossy(&run.stderr).contains(if expected == 101 {
                            ".bounds.1"
                        } else {
                            ".overflow.1"
                        })
                    );
                }
            }
        }
    }
}
