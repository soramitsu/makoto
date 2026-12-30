//! Native behaviour of the 0.2 Core extensions. Run the generated C
//! optimised on every supported host and under ASan and UBSan on Unix.
use crate::emit::translation_unit;
#[path = "fold_stack.rs"]
mod fold_stack;
use crate::Mode;
use makoto_base::Span;
use makoto_core::*;
use makoto_validate::build::*;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

fn u8t() -> Ty {
    Ty::Int(IntTy::U8)
}
fn u64t() -> Ty {
    Ty::Int(IntTy::U64)
}
fn usize_t() -> Ty {
    Ty::Int(IntTy::Usize)
}
fn bx(t: Ty) -> Box<Ty> {
    Box::new(t)
}
fn st(kind: StmtKind) -> Stmt {
    Stmt { kind, site: Site(0), span: Span::DUMMY }
}
fn int(ty: IntTy, value: &str) -> Operand {
    Operand::Const(ConstVal::Int { ty, value: value.to_owned() })
}
fn n64(v: u64) -> Operand {
    int(IntTy::U64, &v.to_string())
}
fn idx(v: u64) -> Operand {
    int(IntTy::Usize, &v.to_string())
}
fn val(o: Operand) -> Arg {
    Arg::Value(o)
}
fn at(local: LocalId, proj: Vec<Proj>) -> Place {
    Place { local, proj }
}

const PRINT_INT: FnId = FnId(0);
const PRINT_UINT: FnId = FnId(1);
const PRINT_BOOL: FnId = FnId(2);
const PRINTLN: FnId = FnId(4);

fn put(x: LocalId) -> Vec<Stmt> {
    vec![call(None, PRINT_UINT, vec![val(copy(x))]), call(None, PRINTLN, vec![])]
}
fn put_int(x: LocalId) -> Vec<Stmt> {
    vec![call(None, PRINT_INT, vec![val(copy(x))]), call(None, PRINTLN, vec![])]
}
fn put_bool(x: LocalId) -> Vec<Stmt> {
    vec![call(None, PRINT_BOOL, vec![val(copy(x))]), call(None, PRINTLN, vec![])]
}

/// The `@builtin` record of one instantiation of a `Heap` or `Sync` family.
fn record(b: &mut ProgramBuilder, i: Intrinsic, args: &[Ty]) -> FnId {
    let sig = match i {
        Intrinsic::Heap(op) => op.signature(args),
        Intrinsic::Sync(op) => op.signature(args),
        _ => None,
    }
    .expect("an instantiable family");
    let locals = sig
        .params
        .iter()
        .map(|p| LocalDecl {
            origin: LocalOrigin::Source { name: p.name.into(), shadow: 0 },
            ty: p.ty.clone(),
            ghost: false,
            mutable: false,
            span: Span::DUMMY,
        })
        .collect();
    let params = sig
        .params
        .iter()
        .enumerate()
        .map(|(k, p)| Param { local: LocalId(k as u32), mode: p.mode })
        .collect();
    let n = b.program().fns.len();
    b.add_fn(Func {
        name: QName::new(INTRINSIC_MODULE, &format!("{}#{n}", intrinsic_name(i))),
        public: true,
        test: false,
        inline_always: false,
        clear_registers: false,
        contract_cases: Vec::new(),
        params,
        ret: sig.ret,
        locals,
        requires: vec![],
        ensures: vec![],
        decreases: vec![],
        effects: i.effect().into_iter().collect(),
        body: None,
        intrinsic: Some(i),
        trait_contract: None,
        partial: false,
        span: Span::DUMMY,
    })
}

fn heap(b: &mut ProgramBuilder, op: HeapOp, t: Ty) -> FnId {
    record(b, Intrinsic::Heap(op), &[t])
}

fn sync(b: &mut ProgramBuilder, op: SyncOp, args: &[Ty]) -> FnId {
    record(b, Intrinsic::Sync(op), args)
}

/// `main::main() -> ()` with `body`, as the entry.
fn main_fn(b: &mut ProgramBuilder, f: FnBuilder, mut body: Vec<Stmt>) {
    body.push(ret_unit());
    let id = b.add_fn(f.finish(body));
    b.set_entry(id);
}

fn set_payloads(program: &mut Program, id: TypeId, payloads: Vec<Vec<Ty>>) {
    let TypeDef::Enum(e) = &mut program.types[id.index()] else { panic!("an enum") };
    e.payloads = payloads;
}

struct Directory(PathBuf);

impl Directory {
    fn new() -> Self {
        static SEQUENCE: AtomicU32 = AtomicU32::new(0);
        loop {
            let sequence = SEQUENCE.fetch_add(1, Ordering::Relaxed);
            let name = format!("makoto-cgen-core02-{}-{sequence}", std::process::id());
            let path = std::env::temp_dir().join(name);
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("cannot create test directory: {e}"),
            }
        }
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A single-threaded stand-in for L10b's runtime with exactly the `rt_abi.h` signatures:
/// a spawned task runs to completion inside `mk_rt_spawn`. It checks lock discipline and
/// task-handle use, so the emitter's protocol is exercised under the sanitizers.
const STUB_RUNTIME: &str = r#"#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef struct { uint32_t word; } mk_lock;
void *mk_heap_alloc(uint64_t size, uint64_t align) { (void)align; return calloc(1, size ? (size_t)size : 1); }
void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {
    (void)old_size; (void)align; return realloc(p, new_size ? (size_t)new_size : 1);
}
void mk_heap_free(void *p, uint64_t size, uint64_t align) { (void)size; (void)align; free(p); }
typedef struct { void *ret; uint64_t size; int live; } task;
static task tasks[64];
static uint64_t next_task = 1;
uint64_t mk_rt_spawn(void (*entry)(void *, void *), void *block, uint64_t ret_size) {
    if (next_task >= 64) return 0;
    uint64_t id = next_task++;
    tasks[id].ret = calloc(1, ret_size ? (size_t)ret_size : 1);
    tasks[id].size = ret_size;
    tasks[id].live = 1;
    entry(block, tasks[id].ret);
    return id;
}
static task *live(uint64_t t) { if (t == 0 || t >= next_task || !tasks[t].live) abort(); return &tasks[t]; }
void mk_rt_join(uint64_t t, void *out) { task *k = live(t); memcpy(out, k->ret, (size_t)k->size); free(k->ret); k->live = 0; }
void mk_rt_detach(uint64_t t, void (*drop)(void *)) { task *k = live(t); if (drop) drop(k->ret); free(k->ret); k->live = 0; }
void mk_rt_cancel(uint64_t t) { (void)live(t); }
void mk_rt_yield(void) {}
int64_t mk_rt_park(uint64_t deadline) { (void)deadline; return 0; }
void mk_rt_unpark(uint64_t id) { (void)id; }
uint64_t mk_rt_current(void) { return 0; }
uint64_t mk_rt_task_id(uint64_t t) { return t; }
uint32_t mk_rt_workers(void) { return 1; }
void mk_rt_lock(mk_lock *l) { if (l->word) abort(); l->word = 1; }
void mk_rt_unlock(mk_lock *l) { if (!l->word) abort(); l->word = 0; }
static uint32_t handles;
void mk_rt_set_max_handles(uint32_t max_handles) { handles = max_handles; }
void mk_rt_main(int argc, char **argv, void (*entry)(void *), void *ret, uint32_t workers, uint32_t stack_kib) {
    (void)argc; (void)argv;
    if (workers != 0 || stack_kib != 256 || handles != 65536) abort();
    entry(ret);
}
"#;

fn test_clang() -> Command {
    #[cfg(windows)]
    return crate::windows_clang::compiler();
    #[cfg(not(windows))]
    Command::new("/usr/bin/clang")
}

pub(super) fn native(source: &str, extra: &[&str], sanitize: bool) -> Output {
    let dir = Directory::new();
    fs::write(dir.0.join("program.c"), source).unwrap();
    let mut cc = test_clang();
    let executable = if cfg!(windows) {
        cc.arg("-fuse-ld=lld");
        "program.exe"
    } else {
        "program"
    };
    cc.current_dir(&dir.0).args([
        "-std=c11",
        if sanitize { "-O0" } else { "-O2" },
        if sanitize { "-fno-wrapv" } else { "-fwrapv" },
        "-fno-strict-aliasing",
        "-Wall",
        "-Wextra",
        "-Werror",
    ]);
    if sanitize {
        #[cfg(windows)]
        crate::windows_clang::sanitize(&mut cc);
        #[cfg(not(windows))]
        cc.args(["-fsanitize=undefined,address", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]);
    }
    cc.arg("program.c");
    for (k, text) in extra.iter().enumerate() {
        let name = format!("extra{k}.c");
        fs::write(dir.0.join(&name), text).unwrap();
        cc.arg(name);
    }
    let compiled = cc.args(["-o", executable]).output().unwrap();
    assert!(compiled.status.success(), "clang: {}\n{source}", String::from_utf8_lossy(&compiled.stderr));
    Command::new(dir.0.join(executable))
        .current_dir(&dir.0)
        .env("UBSAN_OPTIONS", "halt_on_error=1")
        .env("ASAN_OPTIONS", "halt_on_error=1")
        .output()
        .unwrap()
}

#[test]
fn supplied_environment_does_not_import_process_cleanup() {
    let source = br#"fn main() {}
        #[test]
        fn read() uses env, io, alloc {
            let mut out: [u8; 4] = [0u8; 4];
            let size = os_env_get(b"MODE", &mut out);
            print_int(size);
            let arg = os_arg(0, &mut out);
            print_int(arg);
            let mut data: Vec<u8> = vec_new();
            let written = vec_env_copy(&mut data);
            print_int(written);
        }"#;
    let options = makoto_front::Options { package: "env-tests".into(), granted: None };
    let program = makoto_front::check_linked_package_as(
        makoto_front::LanguageProfile::V0_2, &[("src/main.mkt", source)], &options, &[],
    ).unwrap().program;
    let cases = [super::function(&program, "read")];
    let world = crate::TestWorld {
        env: &Default::default(), args: &[], steady_ms: &[], unix_ms: &[], random: &[],
    };
    let code = crate::emit_checked_suite(&program, &cases, &Default::default(), Some(world)).unwrap();
    assert!(code.contains("mk_test_os_env_get(") && code.contains("mk_test_vec_env_copy("));
    assert!(!code.contains("unsetenv("));
    let host = crate::emit_test_suite(&program, &cases).unwrap();
    assert_eq!(host.contains("unsetenv("), !cfg!(any(target_os = "linux", windows)));
    let ordinary = crate::emit_c(&program, Mode::Checked).unwrap();
    for call in ["os_arg", "os_env_get", "vec_env_copy"] {
        // Count the call, excluding the definition present in test worlds.
        let symbol = format!("mk_test_{call}(");
        assert_eq!(host.matches(&symbol).count(), if cfg!(windows) { 2 } else { 0 }, "{call}");
        assert_eq!(code.matches(&symbol).count(), 2, "{call}");
        assert!(!ordinary.contains(&symbol));
    }
}

#[test]
fn world_waits_advance_only_on_expiry() {
    // Observe the exact native deadlines, without depending on wall time.
    let mut unit = String::from(crate::emit::HEADER);
    unit.push_str(crate::tasks::ATOMIC_PRELUDE);
    crate::TestWorld {
        env: &Default::default(),
        args: &[],
        steady_ms: &[1000, 5, 1_500, i64::MAX as u64],
        unix_ms: &[],
        random: &[],
    }
    .emit(&mut unit);
    unit.push_str(r#"
static uint64_t observed;
static int64_t status;
int64_t mk_os_steady_ms(void) { return 5000; }
int64_t mk_rt_park(uint64_t deadline) { observed = deadline; return status; }
int64_t mk_os_sleep_until(uint64_t deadline) { observed = deadline; return status; }
int64_t mk_os_sleep_ms(uint32_t ms) { observed = ms; return status; }
int main(void) {
    if (mk_test_os_steady_ms() != 1000) return 1;
    if (mk_test_os_sleep_until(1100) || observed != 5100) return 2;
    if (mk_test_os_sleep_until(1100) || observed != 0) return 3;
    if (mk_test_os_steady_ms() != 5 || mk_test_os_sleep_ms(20)) return 4;
    if (mk_test_rt_park(UINT64_MAX) || observed != UINT64_MAX) return 5;
    if (mk_test_rt_park(1200) || observed != 5080) return 6;
    status = -1;
    if (!mk_test_os_sleep_until(1500) || !mk_test_os_sleep_ms(100)) return 7;
    status = -mk_world_etimedout;
    if (!mk_test_rt_park(1200) || observed != 5080) return 8;
    if (!mk_test_rt_park(1200) || observed != 0) return 9;
    if (mk_test_os_steady_ns() != 1500000000 || mk_test_os_steady_ns() != -34) return 10;
    return 0;
}
"#);
    let run = native(&unit, &[], false);
    assert!(run.status.success(), "{run:?}");
}

fn emit(program: &Program, mode: Mode) -> String {
    translation_unit(program, mode, &[], None).unwrap_or_else(|e| panic!("{e:?}"))
}

/// Check the exit status and console output for each supported build.
fn check(program: &Program, mode: Mode, extra: &[&str], status: i32, stdout: &str) -> (String, String) {
    let c = emit(program, mode);
    let mut stderr = String::new();
    // Windows CI uses the native CRT in text mode. The pinned LLVM
    // installation provides clang and lld without the sanitizer runtimes.
    #[cfg(windows)]
    let expected = stdout.replace('\n', "\r\n");
    #[cfg(windows)]
    let stdout = expected.as_str();
    let builds: &[bool] = if cfg!(windows) { &[false] } else { &[false, true] };
    for &sanitize in builds {
        let out = native(&c, extra, sanitize);
        stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(
            (out.status.code(), String::from_utf8_lossy(&out.stdout).as_ref()),
            (Some(status), stdout),
            "{mode:?} sanitize={sanitize}\n{stderr}\n{c}"
        );
    }
    (c, stderr)
}

fn both(program: &Program, extra: &[&str], stdout: &str) {
    for mode in [Mode::Checked, Mode::Release] {
        check(program, mode, extra, 0, stdout);
    }
}

#[test]
fn wide_integers_compute_at_both_limits() {
    use BinOp::*;
    let (u128t, i128t) = (Ty::Int(IntTy::U128), Ty::Int(IntTy::I128));
    let mut b = ProgramBuilder::new("wide");
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let a = f.local("a", u128t.clone());
    let k = f.local("k", u128t.clone());
    let hi = f.local("hi", u128t.clone());
    let h64 = f.local("h64", u64t());
    let m = f.local("m", i128t.clone());
    let m1 = f.local("m1", i128t.clone());
    let p = f.local("p", i128t.clone());
    let ks = f.local("ks", i128t.clone());
    let q = f.local("q", i128t.clone());
    let q64 = f.local("q64", Ty::Int(IntTy::I64));
    let r = f.local("r", i128t.clone());
    let r64 = f.local("r64", Ty::Int(IntTy::I64));
    let lt = f.local("lt", Ty::Bool);
    let w = f.local("w", u64t());
    let s = f.local("s", i128t.clone());
    let s64 = f.local("s64", Ty::Int(IntTy::I64));
    let sh = f.local("sh", u128t.clone());
    let sh64 = f.local("sh64", u64t());
    let low = f.local("low", i128t.clone());
    let product = f.local("product", i128t.clone());
    let same = f.local("same", Ty::Bool);
    let wrapped = f.local("wrapped", u128t.clone());
    let zero = f.local("zero", Ty::Bool);
    let big_q = f.local("big_q", u128t.clone());
    let big_r = f.local("big_r", u128t.clone());
    let big_q64 = f.local("big_q64", u64t());
    let big_r_hi = f.local("big_r_hi", u128t.clone());
    let big_r64 = f.local("big_r64", u64t());
    let neg_big = f.local("neg_big", i128t.clone());
    let nr = f.local("nr", i128t.clone());
    let nr64 = f.local("nr64", Ty::Int(IntTy::I64));
    let nq = f.local("nq", i128t.clone());
    let nq64 = f.local("nq64", Ty::Int(IntTy::I64));
    let full = f.local("full", u128t.clone());
    let full_same = f.local("full_same", Ty::Bool);
    let body = [
        vec![
            let_(a, use_(int(IntTy::U128, "340282366920938463463374607431768211455"))),
            let_(k, use_(int(IntTy::U128, "18446744073709551616"))),
            let_(hi, bin(Div, copy(a), copy(k))),
            let_(h64, cast(copy(hi), IntTy::U64)),
        ],
        put(h64),
        vec![
            let_(m, use_(int(IntTy::I128, "-170141183460469231731687303715884105728"))),
            let_(m1, bin(Add, copy(m), int(IntTy::I128, "1"))),
            let_(p, un(UnOp::Neg, copy(m1))),
            let_(ks, use_(int(IntTy::I128, "18446744073709551616"))),
            let_(q, bin(Div, copy(p), copy(ks))),
            let_(q64, cast(copy(q), IntTy::I64)),
        ],
        put_int(q64),
        vec![let_(r, bin(Div, copy(m1), copy(ks))), let_(r64, cast(copy(r), IntTy::I64))],
        put_int(r64),
        vec![let_(lt, bin(Lt, copy(m), copy(m1)))],
        put_bool(lt),
        vec![let_(w, cast_wrap(copy(m), IntTy::U64))],
        put(w),
        vec![
            let_(s, bin(Rem, int(IntTy::I128, "-5"), int(IntTy::I128, "3"))),
            let_(s64, cast(copy(s), IntTy::I64)),
        ],
        put_int(s64),
        vec![let_(sh, bin(Shr, copy(a), int(IntTy::U128, "127"))), let_(sh64, cast(copy(sh), IntTy::U64))],
        put(sh64),
        // The product -2^63 · 2^64 is exactly i128::MIN and does not overflow.
        vec![
            let_(low, use_(int(IntTy::I128, "-9223372036854775808"))),
            let_(product, bin(Mul, copy(low), copy(ks))),
            let_(same, bin(Eq, copy(product), copy(m))),
        ],
        put_bool(same),
        vec![
            let_(wrapped, bin(AddWrap, copy(a), int(IntTy::U128, "1"))),
            let_(zero, bin(Eq, copy(wrapped), int(IntTy::U128, "0"))),
        ],
        put_bool(zero),
        // A divisor above 2^127 gives a quotient of one and a full-width remainder.
        vec![
            let_(big_q, bin(Div, copy(a), int(IntTy::U128, "170141183460469231731687303715884105729"))),
            let_(big_r, bin(Rem, copy(a), int(IntTy::U128, "170141183460469231731687303715884105729"))),
            let_(big_q64, cast(copy(big_q), IntTy::U64)),
            let_(big_r_hi, bin(Shr, copy(big_r), int(IntTy::U128, "64"))),
            let_(big_r64, cast(copy(big_r_hi), IntTy::U64)),
        ],
        put(big_q64),
        put(big_r64),
        vec![
            let_(neg_big, use_(int(IntTy::I128, "-1267650600228229401496703205376"))),
            let_(nr, bin(Rem, copy(neg_big), int(IntTy::I128, "7"))),
            let_(nr64, cast(copy(nr), IntTy::I64)),
            let_(nq, bin(Div, copy(neg_big), int(IntTy::I128, "1237940039285380274899124224"))),
            let_(nq64, cast(copy(nq), IntTy::I64)),
        ],
        put_int(nr64),
        put_int(nq64),
        vec![
            let_(full, bin(Mul, int(IntTy::U128, "18446744073709551615"), int(IntTy::U128, "18446744073709551617"))),
            let_(full_same, bin(Eq, copy(full), copy(a))),
        ],
        put_bool(full_same),
    ]
    .concat();
    main_fn(&mut b, f, body);
    let program = b.finish();
    both(
        &program,
        &[],
        "18446744073709551615\n9223372036854775807\n-9223372036854775807\ntrue\n0\n-2\n1\ntrue\ntrue\n1\n9223372036854775807\n-2\n-1024\ntrue\n",
    );
    let c = emit(&program, Mode::Release);
    assert!(c.contains("typedef unsigned __int128 mk_u128;"), "{c}");
}

#[test]
fn wide_division_matches_rust_on_runtime_operands() {
    use crate::int128;
    use std::fmt::Write;

    // Volatile inputs exercise the helper after optimisation. Compute answers in
    // Rust so the C test needs no platform routines for 128-bit division either.
    let mut rows = String::new();
    let mut pair = |a: u128, b: u128| {
        let (x, y) = (a as i128, b as i128);
        let signed = x.checked_div(y);
        let answers = [
            a, b, a.checked_div(b).unwrap_or(0), a.checked_rem(b).unwrap_or(0),
            signed.unwrap_or(if b == 0 { 0 } else { i128::MIN }) as u128,
            x.checked_rem(y).unwrap_or(0) as u128, u128::from(b == 0), u128::from(signed.is_none()),
        ];
        rows.push('{');
        for n in answers {
            write!(rows, "{},", int128::literal(IntTy::U128, &n.to_string()).unwrap()).unwrap();
        }
        rows.push_str("},\n");
    };
    let mut words = vec![0, 1, 2, 3, 7, u128::MAX];
    for k in [32, 64, 96, 127] {
        let m = 1u128 << k;
        words.extend([m - 1, m, m + 1]);
    }
    for &a in &words {
        for &b in &words {
            pair(a, b);
        }
    }
    // Exercise each normalization distance and its immediate boundary.
    for k in 32..96 {
        pair(u128::MAX, (1u128 << k) + 1);
        pair(u128::MAX, (1u128 << (k + 1)) - 1);
    }
    // The high-word quotient estimate is one too large.
    pair(3u128 << 96, (1u128 << 96) + 1);
    // The high and low trial digits respectively require both corrections.
    pair(0x5ccac9a7e4eb48a355123e4bf7c84173, 0x8105c77ffbbaaa30);
    pair(0x258b3ae9e4c1c4bc7e3849dc8f13b217, 0x1050e58e3c8a57864);
    let mut checks = String::new();
    for (k, ty) in [IntTy::U128, IntTy::I128].into_iter().enumerate() {
        for (j, op) in [BinOp::Div, BinOp::Rem].into_iter().enumerate() {
            let expr = int128::binary(op, ty, "a", "b");
            let [("div_zero", fault)] = &expr.faults[..] else { panic!("missing division guard") };
            let col = 2 + k * 2 + j;
            writeln!(checks, r#"if ({} != v[{col}] || {fault} != v[{}]) {{
                fprintf(stderr, "{ty} {op:?} case %zu\n", i);
                return 1;
            }}"#, expr.value, 6 + k).unwrap();
        }
    }
    let c = format!(r#"#include <stdint.h>
#include <stdio.h>
{}{}
static const volatile mk_u128 vectors[][8] = {{
{rows}}};
int main(void) {{
    for (size_t i = 0; i < sizeof vectors / sizeof *vectors; ++i) {{
        const volatile mk_u128 *v = vectors[i];
        mk_u128 a = v[0], b = v[1];
        {checks}
    }}
    return 0;
}}
"#, int128::PRELUDE, int128::helpers(&checks));
    let builds: &[bool] = if cfg!(windows) { &[false] } else { &[false, true] };
    for &sanitize in builds {
        let result = native(&c, &[], sanitize);
        assert!(result.status.success(), "sanitize={sanitize}: {}", String::from_utf8_lossy(&result.stderr));
    }
}

#[test]
fn wide_overflow_faults_only_in_checked_builds() {
    let u128t = Ty::Int(IntTy::U128);
    let mut b = ProgramBuilder::new("wide_fault");
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let a = f.local("a", u128t.clone());
    let s = f.local("s", u128t);
    let body = vec![
        let_(a, use_(int(IntTy::U128, "340282366920938463463374607431768211455"))),
        let_(s, bin(BinOp::Add, copy(a), int(IntTy::U128, "1"))),
    ];
    main_fn(&mut b, f, body);
    let program = b.finish();
    let (_, stderr) = check(&program, Mode::Checked, &[], 102, "");
    assert!(stderr.contains(".overflow.1"), "{stderr}");
}

/// `enum Shape { Circle(u64), Rect(u64, u64), Empty }` and `area(s: Shape) -> u64`.
fn shapes(b: &mut ProgramBuilder) -> (TypeId, FnId) {
    use BinOp::*;
    let shape = b.add_enum("main", "Shape", &["Circle", "Rect", "Empty"]);
    let mut f = FnBuilder::new("main", "area", u64t());
    let s = f.param("s", Ty::Enum(shape), ParamMode::Value);
    let r = f.local("r", u64t());
    let w = f.local("w", u64t());
    let h = f.local("h", u64t());
    let t0 = f.temp(u64t());
    let t1 = f.temp(u64t());
    let area = b.add_fn(f.finish(vec![switch(
        mov(s),
        vec![
            (Pattern::Bind { variant: 0, binds: vec![Some(r)] }, vec![let_(t0, bin(Mul, copy(r), n64(3))), ret(copy(t0))]),
            (
                Pattern::Bind { variant: 1, binds: vec![Some(w), Some(h)] },
                vec![let_(t1, bin(Mul, copy(w), copy(h))), ret(copy(t1))],
            ),
            (Pattern::Wildcard, vec![ret(n64(0))]),
        ],
    )]));
    (shape, area)
}

#[test]
fn payload_enums_bind_check_project_and_compare() {
    let mut b = ProgramBuilder::new("shapes");
    let (shape, area) = shapes(&mut b);
    let e = Ty::Enum(shape);
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let c = f.local("c", e.clone());
    let x1 = f.local("x1", u64t());
    let rr = f.local("rr", e.clone());
    let x2 = f.local("x2", u64t());
    let em = f.local("em", e.clone());
    let x3 = f.local("x3", u64t());
    let r2 = f.local("r2", e.clone());
    let h = f.local("h", u64t());
    let t = f.local("t", Ty::Int(IntTy::U32));
    let t64 = f.local("t64", u64t());
    let r3 = f.local("r3", e.clone());
    let r4 = f.local("r4", e);
    let same = f.local("same", Ty::Bool);
    let differ = f.local("differ", Ty::Bool);
    let variant = |index, fields| Rvalue::Variant { ty: shape, index, fields };
    let body = [
        vec![let_(c, variant(0, vec![n64(7)])), call(Some(x1), area, vec![val(mov(c))])],
        put(x1),
        vec![let_(rr, variant(1, vec![n64(4), n64(5)])), call(Some(x2), area, vec![val(mov(rr))])],
        put(x2),
        vec![let_(em, variant(2, vec![])), call(Some(x3), area, vec![val(mov(em))])],
        put(x3),
        vec![
            let_(r2, variant(1, vec![n64(6), n64(7)])),
            st(StmtKind::VariantCheck { place: pl(r2), variant: 1 }),
            let_(h, Rvalue::Load(at(r2, vec![Proj::Variant(1), Proj::Field(1)]))),
        ],
        put(h),
        vec![let_(t, Rvalue::Tag(pl(r2))), let_(t64, cast(copy(t), IntTy::U64))],
        put(t64),
        vec![
            let_(r3, variant(1, vec![n64(6), n64(7)])),
            let_(same, bin(BinOp::Eq, copy(r2), copy(r3))),
            let_(r4, variant(0, vec![n64(6)])),
            let_(differ, bin(BinOp::Eq, copy(r2), copy(r4))),
        ],
        put_bool(same),
        put_bool(differ),
    ]
    .concat();
    main_fn(&mut b, f, body);
    let mut program = b.finish();
    set_payloads(&mut program, shape, vec![vec![u64t()], vec![u64t(), u64t()], vec![]]);
    both(&program, &[], "21\n20\n0\n7\n1\ntrue\nfalse\n");
    let c = emit(&program, Mode::Checked);
    assert!(c.contains("uint32_t tag; union { struct { uint64_t f0; } v0; struct { uint64_t f0; uint64_t f1; } v1; } u;"), "{c}");
}

#[test]
fn variant_checks_fault_with_status_106_and_are_erased_in_release() {
    let mut b = ProgramBuilder::new("variant");
    let (shape, _) = shapes(&mut b);
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let e = f.local("e", Ty::Enum(shape));
    let five = f.local("five", u64t());
    let body = [
        vec![
            let_(e, Rvalue::Variant { ty: shape, index: 2, fields: vec![] }),
            st(StmtKind::VariantCheck { place: pl(e), variant: 1 }),
            let_(five, use_(n64(5))),
        ],
        put(five),
    ]
    .concat();
    main_fn(&mut b, f, body);
    let mut program = b.finish();
    set_payloads(&mut program, shape, vec![vec![u64t()], vec![u64t(), u64t()], vec![]]);
    let (_, stderr) = check(&program, Mode::Checked, &[], 106, "");
    assert!(stderr.contains("main::main#s1.variant.1"), "{stderr}");
    let (release, _) = check(&program, Mode::Release, &[], 0, "5\n");
    assert!(!release.contains("106"), "{release}");
}

#[test]
fn vectors_grow_and_edit_through_every_intrinsic() {
    use HeapOp::*;
    let mut b = ProgramBuilder::new("vectors");
    let new = heap(&mut b, VecNew, u64t());
    let reserve = heap(&mut b, VecTryReserve, u64t());
    let push = heap(&mut b, VecPush, u64t());
    let pop = heap(&mut b, VecPop, u64t());
    let insert = heap(&mut b, VecInsert, u64t());
    let remove = heap(&mut b, VecRemove, u64t());
    let swap_remove = heap(&mut b, VecSwapRemove, u64t());
    let truncate = heap(&mut b, VecTruncate, u64t());
    let extend = heap(&mut b, VecExtendFromSlice, u64t());
    let reverse = heap(&mut b, VecReverse, u64t());
    let capacity = heap(&mut b, VecCapacity, u64t());
    let swap = heap(&mut b, SliceSwap, u64t());
    let vec_ty = Ty::Vec(bx(u64t()));
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Alloc);
    let v = f.local_mut("v", vec_ty);
    let ok = f.local("ok", Ty::Bool);
    let popped = f.local("popped", Ty::Option(bx(u64t())));
    let x = f.local("x", u64t());
    let n = f.local("n", usize_t());
    let n64_ = f.local("n64", u64t());
    let arr = f.local("arr", Ty::Array(bx(u64t()), 3));
    let removed = f.local("removed", u64t());
    let swapped = f.local("swapped", u64t());
    let cap = f.local("cap", usize_t());
    let cap64 = f.local("cap64", u64t());
    let i = f.local_mut("i", usize_t());
    let len = f.local("len", usize_t());
    let more = f.local("more", Ty::Bool);
    let j = f.local("j", usize_t());
    let item = f.local("item", u64t());
    let i1 = f.local("i1", usize_t());
    let vm = || Arg::Mut(pl(v));
    let body = [
        vec![
            call(Some(v), new, vec![]),
            call(Some(ok), reserve, vec![vm(), val(idx(3))]),
            call(None, push, vec![vm(), val(n64(10))]),
            call(None, push, vec![vm(), val(n64(20))]),
            call(None, push, vec![vm(), val(n64(30))]),
            call(Some(popped), pop, vec![vm()]),
            switch(copy(popped), vec![(Pattern::Some(Some(x)), put(x)), (Pattern::None, vec![])]),
            let_(n, Rvalue::Len(pl(v))),
            let_(n64_, cast(copy(n), IntTy::U64)),
        ],
        put(n64_),
        vec![
            let_(arr, Rvalue::Array(vec![n64(1), n64(2), n64(3)])),
            call(Some(ok), reserve, vec![vm(), val(idx(3))]),
            call(None, extend, vec![vm(), Arg::Shared(pl(arr))]),
            call(None, reverse, vec![vm()]),
            call(Some(ok), reserve, vec![vm(), val(idx(1))]),
            call(None, insert, vec![vm(), val(idx(0)), val(n64(99))]),
            call(Some(removed), remove, vec![vm(), val(idx(1))]),
        ],
        put(removed),
        vec![call(Some(swapped), swap_remove, vec![vm(), val(idx(0))])],
        put(swapped),
        vec![
            call(None, swap, vec![vm(), val(idx(0)), val(idx(3))]),
            call(None, truncate, vec![vm(), val(idx(3))]),
            call(Some(cap), capacity, vec![Arg::Shared(pl(v))]),
            let_(cap64, cast(copy(cap), IntTy::U64)),
        ],
        put(cap64),
        vec![
            let_(i, use_(idx(0))),
            while_(
                vec![let_(len, Rvalue::Len(pl(v))), let_(more, bin(BinOp::Lt, copy(i), copy(len)))],
                copy(more),
                vec![],
                vec![],
                [
                    vec![
                        bounds_check(j, copy(i), pl(v)),
                        let_(item, Rvalue::Load(pl_index(pl(v), j))),
                    ],
                    put(item),
                    vec![let_(i1, bin(BinOp::Add, copy(i), idx(1))), assign(pl(i), copy(i1))],
                ]
                .concat(),
            ),
            st(StmtKind::Drop { place: pl(v) }),
        ],
    ]
    .concat();
    main_fn(&mut b, f, body);
    let program = b.finish();
    both(&program, &[], "30\n2\n3\n99\n6\n20\n2\n1\n");
}

#[test]
fn boxes_shared_cells_and_recursive_enums_release_exactly_once() {
    use HeapOp::*;
    let mut b = ProgramBuilder::new("boxes");
    let list = b.add_enum("main", "List", &["Nil", "Cons"]);
    let list_ty = Ty::Enum(list);
    let box_u64 = Ty::Box(bx(u64t()));
    let new = heap(&mut b, VecNew, box_u64.clone());
    let reserve = heap(&mut b, VecTryReserve, box_u64.clone());
    let push = heap(&mut b, VecPush, box_u64.clone());
    let pop = heap(&mut b, VecPop, box_u64.clone());
    let truncate = heap(&mut b, VecTruncate, box_u64.clone());
    let box_new = heap(&mut b, BoxTryNew, u64t());
    let shared_new = heap(&mut b, SharedTryNew, u64t());
    let clone = heap(&mut b, SharedClone, u64t());
    let box_list = heap(&mut b, BoxTryNew, list_ty.clone());
    let shared_vec_new = heap(&mut b, SharedTryNew, Ty::Vec(bx(u64t())));
    let shared_vec_clone = heap(&mut b, SharedClone, Ty::Vec(bx(u64t())));
    let u64_new = heap(&mut b, VecNew, u64t());
    let u64_reserve = heap(&mut b, VecTryReserve, u64t());
    let u64_push = heap(&mut b, VecPush, u64t());
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Alloc);
    let opt_box = Ty::Option(bx(box_u64.clone()));
    let vb = f.local_mut("vb", Ty::Vec(bx(box_u64.clone())));
    let ok = f.local("ok", Ty::Bool);
    let ob = f.local("ob", opt_box.clone());
    let b1 = f.local("b1", box_u64.clone());
    let ob2 = f.local("ob2", opt_box.clone());
    let b2 = f.local("b2", box_u64.clone());
    let pb = f.local("pb", opt_box.clone());
    let b3 = f.local("b3", box_u64.clone());
    let u = f.local("u", u64t());
    let ob4 = f.local("ob4", opt_box);
    let b4 = f.local("b4", box_u64);
    let y = f.local("y", u64t());
    let os = f.local("os", Ty::Option(bx(Ty::Shared(bx(u64t())))));
    let s1 = f.local("s1", Ty::Shared(bx(u64t())));
    let s2 = f.local("s2", Ty::Shared(bx(u64t())));
    let z = f.local("z", u64t());
    let nil = f.local("nil", list_ty.clone());
    let on = f.local("on", Ty::Option(bx(Ty::Box(bx(list_ty.clone())))));
    let tail = f.local("tail", Ty::Box(bx(list_ty.clone())));
    let cons = f.local("cons", list_ty.clone());
    let head = f.local("head", u64t());
    let inner = f.local_mut("inner", Ty::Vec(bx(u64t())));
    let osv = f.local("osv", Ty::Option(bx(Ty::Shared(bx(Ty::Vec(bx(u64t())))))));
    let sv1 = f.local("sv1", Ty::Shared(bx(Ty::Vec(bx(u64t())))));
    let sv2 = f.local("sv2", Ty::Shared(bx(Ty::Vec(bx(u64t())))));
    let len = f.local("len", usize_t());
    let len64 = f.local("len64", u64t());
    let vbm = || Arg::Mut(pl(vb));
    let body = [
        vec![
            call(Some(vb), new, vec![]),
            call(Some(ok), reserve, vec![vbm(), val(idx(2))]),
            call(Some(ob), box_new, vec![val(n64(5))]),
            switch(mov(ob), vec![(Pattern::Some(Some(b1)), vec![call(None, push, vec![vbm(), val(mov(b1))])]), (Pattern::None, vec![])]),
            call(Some(ob2), box_new, vec![val(n64(6))]),
            switch(mov(ob2), vec![(Pattern::Some(Some(b2)), vec![call(None, push, vec![vbm(), val(mov(b2))])]), (Pattern::None, vec![])]),
            call(Some(pb), pop, vec![vbm()]),
            switch(
                mov(pb),
                vec![(Pattern::Some(Some(b3)), [vec![let_(u, Rvalue::Unbox(mov(b3)))], put(u)].concat()), (Pattern::None, vec![])],
            ),
            call(None, truncate, vec![vbm(), val(idx(0))]),
            st(StmtKind::Drop { place: pl(vb) }),
            call(Some(ob4), box_new, vec![val(n64(1))]),
            switch(
                mov(ob4),
                vec![
                    (
                        Pattern::Some(Some(b4)),
                        [
                            vec![
                                assign(at(b4, vec![Proj::Deref]), n64(8)),
                                let_(y, Rvalue::Load(at(b4, vec![Proj::Deref]))),
                            ],
                            put(y),
                            vec![st(StmtKind::Drop { place: pl(b4) })],
                        ]
                        .concat(),
                    ),
                    (Pattern::None, vec![]),
                ],
            ),
            call(Some(os), shared_new, vec![val(n64(41))]),
            switch(
                mov(os),
                vec![
                    (
                        Pattern::Some(Some(s1)),
                        [
                            vec![
                                call(Some(s2), clone, vec![Arg::Shared(pl(s1))]),
                                let_(z, Rvalue::Load(at(s2, vec![Proj::Deref]))),
                            ],
                            put(z),
                            vec![st(StmtKind::Drop { place: pl(s2) }), st(StmtKind::Drop { place: pl(s1) })],
                        ]
                        .concat(),
                    ),
                    (Pattern::None, vec![]),
                ],
            ),
            // Cons(3, Box(Nil)): the payload binds the head and drops the boxed tail.
            let_(nil, Rvalue::Variant { ty: list, index: 0, fields: vec![] }),
            call(Some(on), box_list, vec![val(mov(nil))]),
            switch(
                mov(on),
                vec![
                    (
                        Pattern::Some(Some(tail)),
                        vec![
                            let_(cons, Rvalue::Variant { ty: list, index: 1, fields: vec![n64(3), mov(tail)] }),
                            switch(
                                mov(cons),
                                vec![
                                    (Pattern::Bind { variant: 1, binds: vec![Some(head), None] }, put(head)),
                                    (Pattern::Wildcard, vec![]),
                                ],
                            ),
                        ],
                    ),
                    (Pattern::None, vec![]),
                ],
            ),
            // A shared vector: the last of two owners frees the elements once.
            call(Some(inner), u64_new, vec![]),
            call(Some(ok), u64_reserve, vec![Arg::Mut(pl(inner)), val(idx(1))]),
            call(None, u64_push, vec![Arg::Mut(pl(inner)), val(n64(4))]),
            call(Some(osv), shared_vec_new, vec![val(mov(inner))]),
            switch(
                mov(osv),
                vec![
                    (
                        Pattern::Some(Some(sv1)),
                        [
                            vec![
                                call(Some(sv2), shared_vec_clone, vec![Arg::Shared(pl(sv1))]),
                                st(StmtKind::Drop { place: pl(sv1) }),
                                let_(len, Rvalue::Len(at(sv2, vec![Proj::Deref]))),
                                let_(len64, cast(copy(len), IntTy::U64)),
                            ],
                            put(len64),
                            vec![st(StmtKind::Drop { place: pl(sv2) })],
                        ]
                        .concat(),
                    ),
                    (Pattern::None, vec![]),
                ],
            ),
        ],
    ]
    .concat();
    main_fn(&mut b, f, body);
    let mut program = b.finish();
    let list_ty = Ty::Enum(list);
    set_payloads(&mut program, list, vec![vec![], vec![u64t(), Ty::Box(bx(list_ty))]]);
    both(&program, &[], "6\n8\n41\n3\n1\n");
    let c = emit(&program, Mode::Release);
    // The recursive enum is forward-declared at the pointer and defined with its tag.
    assert!(c.contains(&format!("typedef struct mk_e{0} mk_e{0};", list.0)), "{c}");
    assert!(c.contains(&format!("struct mk_e{} {{", list.0)), "{c}");
}

#[test]
fn loop_exits_leave_or_restart_the_named_loop() {
    use BinOp::*;
    let mut b = ProgramBuilder::new("loops");
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let i = f.local_mut("i", u64t());
    let total = f.local_mut("total", u64t());
    let c = f.local("c", Ty::Bool);
    let i1 = f.local("i1", u64t());
    let r = f.local("r", u64t());
    let even = f.local("even", Ty::Bool);
    let big = f.local("big", Ty::Bool);
    let t1 = f.local("t1", u64t());
    let j = f.local_mut("j", u64t());
    let k = f.local_mut("k", u64t());
    let cj = f.local("cj", Ty::Bool);
    let ck = f.local("ck", Ty::Bool);
    let j1 = f.local("j1", u64t());
    let k1 = f.local("k1", u64t());
    let jk = f.local("jk", u64t());
    let six = f.local("six", Ty::Bool);
    let body = [
        vec![
            let_(i, use_(n64(0))),
            let_(total, use_(n64(0))),
            while_(
                vec![let_(c, bin(Lt, copy(i), n64(10)))],
                copy(c),
                vec![],
                vec![],
                vec![
                    let_(i1, bin(Add, copy(i), n64(1))),
                    assign(pl(i), copy(i1)),
                    let_(r, bin(Rem, copy(i), n64(2))),
                    let_(even, bin(Eq, copy(r), n64(0))),
                    if_(copy(even), vec![st(StmtKind::Continue { depth: 0 })], vec![]),
                    let_(big, bin(Gt, copy(i), n64(7))),
                    if_(copy(big), vec![st(StmtKind::Break { depth: 0 })], vec![]),
                    let_(t1, bin(Add, copy(total), copy(i))),
                    assign(pl(total), copy(t1)),
                ],
            ),
        ],
        put(total),
        vec![
            let_(j, use_(n64(0))),
            let_(k, use_(n64(0))),
            while_(
                vec![let_(cj, bin(Lt, copy(j), n64(5)))],
                copy(cj),
                vec![],
                vec![],
                vec![
                    let_(j1, bin(Add, copy(j), n64(1))),
                    assign(pl(j), copy(j1)),
                    assign(pl(k), n64(0)),
                    while_(
                        vec![let_(ck, bin(Lt, copy(k), n64(5)))],
                        copy(ck),
                        vec![],
                        vec![],
                        vec![
                            let_(k1, bin(Add, copy(k), n64(1))),
                            assign(pl(k), copy(k1)),
                            let_(jk, bin(Mul, copy(j), copy(k))),
                            let_(six, bin(Eq, copy(jk), n64(6))),
                            if_(copy(six), vec![st(StmtKind::Break { depth: 1 })], vec![]),
                        ],
                    ),
                ],
            ),
        ],
        put(j),
        put(k),
    ]
    .concat();
    main_fn(&mut b, f, body);
    let program = b.finish();
    both(&program, &[], "16\n2\n3\n");
}

/// `sum(s: &[u8]) -> u64`.
fn sum_bytes(b: &mut ProgramBuilder) -> FnId {
    use BinOp::*;
    let mut f = FnBuilder::new("main", "sum", u64t());
    let s = f.param("s", Ty::Slice(bx(u8t())), ParamMode::Ref);
    let i = f.local_mut("i", usize_t());
    let acc = f.local_mut("acc", u64t());
    let n = f.local("n", usize_t());
    let more = f.local("more", Ty::Bool);
    let j = f.local("j", usize_t());
    let e = f.local("e", u8t());
    let e64 = f.local("e64", u64t());
    let a1 = f.local("a1", u64t());
    let i1 = f.local("i1", usize_t());
    b.add_fn(f.finish(vec![
        let_(i, use_(idx(0))),
        let_(acc, use_(n64(0))),
        let_(n, Rvalue::Len(pl(s))),
        while_(
            vec![let_(more, bin(Lt, copy(i), copy(n)))],
            copy(more),
            vec![],
            vec![],
            vec![
                bounds_check(j, copy(i), pl(s)),
                let_(e, Rvalue::Load(pl_index(pl(s), j))),
                let_(e64, cast(copy(e), IntTy::U64)),
                let_(a1, bin(Add, copy(acc), copy(e64))),
                assign(pl(acc), copy(a1)),
                let_(i1, bin(Add, copy(i), idx(1))),
                assign(pl(i), copy(i1)),
            ],
        ),
        ret(copy(acc)),
    ]))
}

#[test]
fn services_program_hoists_slice_checks_only_for_ordinary_scalar_helpers() {
    let source = r#"
        fn credit(total: &mut u8, amount: u8) -> bool {
            total += amount;
            amount != 0
        }
        fn settle(rows: &[u8], end: usize) -> u8 {
            let mut i = 0usize;
            let mut total = 0u8;
            while i < end decreases end - i {
                let ok = credit(&mut total, rows[i]);
                if !ok { return total; }
                i += 1;
            }
            total
        }
        fn main() -> u8 {
            let n = 3u128;
            let rows = [1u8, 2u8, 3u8];
            settle(&rows, n as usize)
        }
    "#;
    let program = |src: &str| {
        makoto_front::check_linked_package_as(
            makoto_front::LanguageProfile::V0_2,
            &[("src/main.mkt", src.as_bytes())],
            &makoto_front::Options {
                package: "settle".into(),
                granted: None,
            },
            &[],
        )
        .unwrap()
        .program
    };
    let p = program(source);
    assert!(crate::profile::uses_02(&p));
    for mode in [Mode::Checked, Mode::Release] {
        let (c, stderr) = check(&p, mode, &[], 6, "");
        assert!(super::implementation(&c, &p, "settle").contains("if (v1 <= v0->len)"));
        assert!(stderr.is_empty(), "{stderr}");
    }
    let short = program(&source.replace("3u128", "4u128"));
    let (_, stderr) = check(&short, Mode::Checked, &[], 101, "");
    assert!(stderr.contains(".bounds.1"), "{stderr}");
    // An unproved caller takes the same defined release fallback as before.
    let (_, stderr) = check(&short, Mode::Release, &[], 7, "");
    assert!(stderr.is_empty(), "{stderr}");

    let labelled = program(&source.replace("if !ok { return total; }", "if !ok { break; }"));
    let (c, _) = check(&labelled, Mode::Checked, &[], 6, "");
    let body = super::implementation(&c, &labelled, "settle");
    assert!(body.contains("goto mk_break_"));
    assert!(!body.contains("if (v1 <= v0->len)"));
}

#[test]
fn ranges_lend_subslices_of_arrays_and_vectors() {
    use HeapOp::*;
    let mut b = ProgramBuilder::new("ranges");
    let sum = sum_bytes(&mut b);
    let new = heap(&mut b, VecNew, u8t());
    let reserve = heap(&mut b, VecTryReserve, u8t());
    let push = heap(&mut b, VecPush, u8t());
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Alloc);
    let arr = f.local("arr", Ty::Array(bx(u8t()), 6));
    let lo = f.local("lo", usize_t());
    let hi = f.local("hi", usize_t());
    let x = f.local("x", u64t());
    let v = f.local_mut("v", Ty::Vec(bx(u8t())));
    let ok = f.local("ok", Ty::Bool);
    let lo2 = f.local("lo2", usize_t());
    let hi2 = f.local("hi2", usize_t());
    let x2 = f.local("x2", u64t());
    let x3 = f.local("x3", u64t());
    let ve = f.local("ve", Ty::Vec(bx(u8t())));
    let lo3 = f.local("lo3", usize_t());
    let hi3 = f.local("hi3", usize_t());
    let x4 = f.local("x4", u64t());
    let byte = |v: u64| int(IntTy::U8, &v.to_string());
    let range = |place: LocalId, lo, hi, lo_dst, hi_dst| st(StmtKind::RangeCheck { place: pl(place), lo, hi, lo_dst, hi_dst });
    let body = [
        vec![
            let_(arr, Rvalue::Array((1..=6).map(byte).collect())),
            range(arr, idx(1), idx(4), lo, hi),
            call(Some(x), sum, vec![Arg::Shared(at(arr, vec![Proj::Range(lo, hi)]))]),
        ],
        put(x),
        vec![
            call(Some(v), new, vec![]),
            call(Some(ok), reserve, vec![Arg::Mut(pl(v)), val(idx(4))]),
            call(None, push, vec![Arg::Mut(pl(v)), val(byte(7))]),
            call(None, push, vec![Arg::Mut(pl(v)), val(byte(8))]),
            call(None, push, vec![Arg::Mut(pl(v)), val(byte(9))]),
            range(v, idx(1), idx(3), lo2, hi2),
            call(Some(x2), sum, vec![Arg::Shared(at(v, vec![Proj::Range(lo2, hi2)]))]),
        ],
        put(x2),
        vec![call(Some(x3), sum, vec![Arg::Shared(pl(v))])],
        put(x3),
        // The empty vector has no storage; its only range is [0, 0).
        vec![
            call(Some(ve), new, vec![]),
            range(ve, idx(0), idx(0), lo3, hi3),
            call(Some(x4), sum, vec![Arg::Shared(at(ve, vec![Proj::Range(lo3, hi3)]))]),
        ],
        put(x4),
        vec![st(StmtKind::Drop { place: pl(v) }), st(StmtKind::Drop { place: pl(ve) })],
    ]
    .concat();
    main_fn(&mut b, f, body);
    let program = b.finish();
    both(&program, &[], "9\n17\n24\n0\n");
}

#[test]
fn range_checks_fault_in_checked_builds_and_clamp_in_release() {
    let mut b = ProgramBuilder::new("range_fault");
    let sum = sum_bytes(&mut b);
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    let arr = f.local("arr", Ty::Array(bx(u8t()), 6));
    let lo = f.local("lo", usize_t());
    let hi = f.local("hi", usize_t());
    let x = f.local("x", u64t());
    let body = [
        vec![
            let_(arr, Rvalue::Array((1..=6).map(|v: u64| int(IntTy::U8, &v.to_string())).collect())),
            st(StmtKind::RangeCheck { place: pl(arr), lo: idx(1), hi: idx(9), lo_dst: lo, hi_dst: hi }),
            call(Some(x), sum, vec![Arg::Shared(at(arr, vec![Proj::Range(lo, hi)]))]),
        ],
        put(x),
    ]
    .concat();
    main_fn(&mut b, f, body);
    let program = b.finish();
    let (_, stderr) = check(&program, Mode::Checked, &[], 101, "");
    assert!(stderr.contains(".bounds.1"), "{stderr}");
    check(&program, Mode::Release, &[], 0, "20\n");
}

#[test]
fn nested_constant_initializers_keep_field_order_and_separators() {
    fn program(value: Spec) -> Program {
        let mut b = ProgramBuilder::new("constants");
        let mut borrow = FnBuilder::new("main", "borrow", Ty::Unit);
        borrow.param("data", value.ty.clone(), ParamMode::Ref);
        let read = b.add_fn(borrow.finish(vec![ret_unit()]));
        b.add_const("main", "DATA", value.ty.clone(), value);
        main_fn(&mut b, FnBuilder::new("main", "main", Ty::Unit), vec![
            call(None, read, vec![Arg::Const(0)]),
            call(None, read, vec![Arg::Const(0)]),
        ]);
        b.finish()
    }

    for n in [0, 1, 3, 257] {
        let row = s_int_array(IntTy::U8, &[0, 255, 3]);
        let explicit = program(s_array(row.ty.clone(), vec![row; n]));
        let expected = if n == 0 {
            "{0}".to_owned()
        } else {
            let rows = vec!["{ .data = { UINT64_C(0), UINT64_C(255), UINT64_C(3) } }"; n];
            format!("{{ .data = {{ {} }} }}", rows.join(", "))
        };
        for mode in [Mode::Checked, Mode::Release] {
            let source = crate::emit_c(&explicit, mode).unwrap_or_else(|errors| panic!("{errors:?}"));
            assert_eq!(source.matches(&format!(" mk_const0 = {expected};\n")).count(), 1);
        }
    }
}

#[test]
fn constant_loans_read_one_copy_in_read_only_data() {
    let mut b = ProgramBuilder::new("consts");
    let sum = sum_bytes(&mut b);
    let print_bytes = b.add_fn(intrinsic_func(Intrinsic::PrintBytes));
    b.add_const("main", "K", Ty::Array(bx(u8t()), 4), s_int_array(IntTy::U8, &[1, 2, 3, 4]));
    b.add_const("main", "HI", Ty::Array(bx(u8t()), 3), s_int_array(IntTy::U8, &[104, 105, 10]));
    b.add_const("main", "EMPTY", Ty::Array(bx(u8t()), 0), s_int_array(IntTy::U8, &[]));
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Io);
    let x = f.local("x", u64t());
    let y = f.local("y", u64t());
    let body = [
        vec![call(None, print_bytes, vec![Arg::Const(2)]), call(Some(x), sum, vec![Arg::Const(0)])],
        put(x),
        vec![call(None, print_bytes, vec![Arg::Const(1)]), call(Some(y), sum, vec![Arg::Const(0)])],
        put(y),
    ]
    .concat();
    main_fn(&mut b, f, body);
    let program = b.finish();
    both(&program, &[], "10\nhi\n10\n");
    let c = emit(&program, Mode::Release);
    assert!(!c.contains("mk_const2"), "{c}");
    assert_eq!(c.matches("static const mk_a4_uint8_t mk_const0 =").count(), 1, "{c}");
}

/// Regression (C0101 "vec_extend_from_slice takes a shared slice" after the proofs had
/// passed): the source of `vec_extend_from_slice(&mut v, &C)` is a constant loan
/// (`Arg::Const`), of bytes, of an empty array, or of wider elements.
#[test]
fn vectors_extend_from_constant_loans() {
    use HeapOp::*;
    let mut b = ProgramBuilder::new("const_extend");
    let new = heap(&mut b, VecNew, u8t());
    let reserve = heap(&mut b, VecTryReserve, u8t());
    let extend = heap(&mut b, VecExtendFromSlice, u8t());
    let new64 = heap(&mut b, VecNew, u64t());
    let reserve64 = heap(&mut b, VecTryReserve, u64t());
    let extend64 = heap(&mut b, VecExtendFromSlice, u64t());
    b.add_const("main", "H2", Ty::Array(bx(u8t()), 3), s_int_array(IntTy::U8, &[2, 104, 50]));
    b.add_const("main", "EMPTY", Ty::Array(bx(u8t()), 0), s_int_array(IntTy::U8, &[]));
    b.add_const("main", "W", Ty::Array(bx(u64t()), 2), s_int_array(IntTy::U64, &[7, 9]));
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Alloc).uses(Effect::Io);
    let v = f.local_mut("v", Ty::Vec(bx(u8t())));
    let w = f.local_mut("w", Ty::Vec(bx(u64t())));
    let ok = f.local("ok", Ty::Bool);
    let ok64 = f.local("ok64", Ty::Bool);
    let n = f.local("n", usize_t());
    let n64_ = f.local("n64", u64t());
    let j = f.local("j", usize_t());
    let byte = f.local("byte", u8t());
    let byte64 = f.local("byte64", u64t());
    let k = f.local("k", usize_t());
    let item = f.local("item", u64t());
    let body = [
        vec![
            call(Some(v), new, vec![]),
            call(Some(ok), reserve, vec![Arg::Mut(pl(v)), val(idx(6))]),
            call(None, extend, vec![Arg::Mut(pl(v)), Arg::Const(0)]),
            call(None, extend, vec![Arg::Mut(pl(v)), Arg::Const(1)]),
            call(None, extend, vec![Arg::Mut(pl(v)), Arg::Const(0)]),
            let_(n, Rvalue::Len(pl(v))),
            let_(n64_, cast(copy(n), IntTy::U64)),
        ],
        put(n64_),
        vec![
            bounds_check(j, idx(4), pl(v)),
            let_(byte, Rvalue::Load(pl_index(pl(v), j))),
            let_(byte64, cast(copy(byte), IntTy::U64)),
        ],
        put(byte64),
        vec![
            call(Some(w), new64, vec![]),
            call(Some(ok64), reserve64, vec![Arg::Mut(pl(w)), val(idx(2))]),
            call(None, extend64, vec![Arg::Mut(pl(w)), Arg::Const(2)]),
            bounds_check(k, idx(1), pl(w)),
            let_(item, Rvalue::Load(pl_index(pl(w), k))),
        ],
        put(item),
        vec![st(StmtKind::Drop { place: pl(v) }), st(StmtKind::Drop { place: pl(w) })],
    ]
    .concat();
    main_fn(&mut b, f, body);
    let program = b.finish();
    both(&program, &[], "6\n104\n9\n");
    let c = emit(&program, Mode::Release);
    assert!(!c.contains("mk_const1"), "the empty array needs no object:\n{c}");
}

#[test]
fn tasks_locks_and_atomics_follow_the_runtime_protocol() {
    use BinOp::*;
    let mut b = ProgramBuilder::new("tasks");
    let mut work = FnBuilder::new("main", "work", u64t());
    let x = work.param("x", u64t(), ParamMode::Value);
    let y = work.temp(u64t());
    let work = b.add_fn(work.finish(vec![let_(y, bin(Mul, copy(x), n64(2))), ret(copy(y))]));
    let mut inc = FnBuilder::new("main", "inc", u64t());
    inc.uses(Effect::Alloc);
    let boxed = inc.param("b", Ty::Box(bx(u64t())), ParamMode::Value);
    let v = inc.temp(u64t());
    let w = inc.temp(u64t());
    let inc = b.add_fn(inc.finish(vec![let_(v, Rvalue::Unbox(mov(boxed))), let_(w, bin(Add, copy(v), n64(1))), ret(copy(w))]));
    let mut bump = FnBuilder::new("main", "bump", u64t());
    let cell = bump.param("c", u64t(), ParamMode::RefMut);
    let k = bump.param("k", u64t(), ParamMode::Value);
    let t = bump.temp(u64t());
    let bump = b.add_fn(bump.finish(vec![let_(t, bin(Add, copy(cell), copy(k))), assign(pl(cell), copy(t)), ret(copy(t))]));
    let join = sync(&mut b, SyncOp::TaskJoin, &[u64t()]);
    let detach = sync(&mut b, SyncOp::TaskDetach, &[u64t()]);
    let box_new = heap(&mut b, HeapOp::BoxTryNew, u64t());
    let mutex_new = sync(&mut b, SyncOp::MutexNew, &[u64t()]);
    let into_inner = sync(&mut b, SyncOp::MutexIntoInner, &[u64t()]);
    let atomic_new = sync(&mut b, SyncOp::AtomicNew, &[u64t()]);
    let fetch_add = sync(&mut b, SyncOp::AtomicFetchAddWrap, &[u64t()]);
    let load = sync(&mut b, SyncOp::AtomicLoad, &[u64t()]);
    let cas = sync(&mut b, SyncOp::AtomicCompareExchange, &[u64t()]);
    let swap = sync(&mut b, SyncOp::AtomicSwap, &[u64t()]);
    let atomic_inner = sync(&mut b, SyncOp::AtomicIntoInner, &[u64t()]);
    let workers = sync(&mut b, SyncOp::RuntimeWorkers, &[]);
    let task = Ty::Task(bx(u64t()));
    let opt_task = Ty::Option(bx(task.clone()));
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Io).uses(Effect::Alloc).uses(Effect::Thread);
    let t1 = f.local("t1", opt_task.clone());
    let h1 = f.local("h1", task.clone());
    let r1 = f.local("r1", u64t());
    let ob = f.local("ob", Ty::Option(bx(Ty::Box(bx(u64t())))));
    let bb = f.local("bb", Ty::Box(bx(u64t())));
    let t2 = f.local("t2", opt_task.clone());
    let h2 = f.local("h2", task.clone());
    let r2 = f.local("r2", u64t());
    let m = f.local_mut("m", Ty::Mutex(bx(u64t())));
    let r3 = f.local("r3", u64t());
    let r4 = f.local("r4", u64t());
    let a = f.local("a", Ty::Atomic(bx(u64t())));
    let a1 = f.local("a1", u64t());
    let a2 = f.local("a2", u64t());
    let a3 = f.local("a3", u64t());
    let a4 = f.local("a4", u64t());
    let a5 = f.local("a5", u64t());
    let a6 = f.local("a6", u64t());
    let t5 = f.local("t5", opt_task);
    let h5 = f.local("h5", task);
    let nw = f.local("nw", Ty::Int(IntTy::U32));
    let nw64 = f.local("nw64", u64t());
    let shared_a = || Arg::Shared(pl(a));
    let body = [
        vec![
            st(StmtKind::Spawn { dst: t1, callee: work, args: vec![n64(21)] }),
            switch(
                mov(t1),
                vec![
                    (Pattern::Some(Some(h1)), [vec![call(Some(r1), join, vec![val(mov(h1))])], put(r1)].concat()),
                    (Pattern::None, vec![]),
                ],
            ),
            call(Some(ob), box_new, vec![val(n64(9))]),
            switch(
                mov(ob),
                vec![
                    (
                        Pattern::Some(Some(bb)),
                        vec![
                            st(StmtKind::Spawn { dst: t2, callee: inc, args: vec![mov(bb)] }),
                            switch(
                                mov(t2),
                                vec![
                                    (Pattern::Some(Some(h2)), [vec![call(Some(r2), join, vec![val(mov(h2))])], put(r2)].concat()),
                                    (Pattern::None, vec![]),
                                ],
                            ),
                        ],
                    ),
                    (Pattern::None, vec![]),
                ],
            ),
            call(Some(m), mutex_new, vec![val(n64(5))]),
            st(StmtKind::WithLock { dst: Some(r3), mutex: pl(m), callee: bump, args: vec![val(n64(3))] }),
        ],
        put(r3),
        vec![call(Some(r4), into_inner, vec![val(mov(m))])],
        put(r4),
        vec![call(Some(a), atomic_new, vec![val(n64(1))]), call(Some(a1), fetch_add, vec![shared_a(), val(n64(2))])],
        put(a1),
        vec![call(Some(a2), load, vec![shared_a()])],
        put(a2),
        vec![call(Some(a3), cas, vec![shared_a(), val(n64(3)), val(n64(7))])],
        put(a3),
        vec![call(Some(a4), load, vec![shared_a()])],
        put(a4),
        vec![call(Some(a5), swap, vec![shared_a(), val(n64(9))])],
        put(a5),
        vec![call(Some(a6), atomic_inner, vec![val(mov(a))])],
        put(a6),
        vec![
            st(StmtKind::Spawn { dst: t5, callee: work, args: vec![n64(1)] }),
            switch(
                mov(t5),
                vec![(Pattern::Some(Some(h5)), vec![call(None, detach, vec![val(mov(h5))])]), (Pattern::None, vec![])],
            ),
            call(Some(nw), workers, vec![]),
            let_(nw64, cast(copy(nw), IntTy::U64)),
        ],
        put(nw64),
    ]
    .concat();
    main_fn(&mut b, f, body);
    let program = b.finish();
    both(&program, &[STUB_RUNTIME], "42\n10\n8\n8\n1\n3\n3\n7\n7\n9\n1\n");
    let c = emit(&program, Mode::Release);
    // The exclusive loan of the lock content is the callee's only access path.
    assert!(c.contains(&format!("mk_fn{}(uint64_t *restrict v0, uint64_t v1)", bump.0)), "{c}");
    let limit = c.find("mk_rt_set_max_handles(UINT32_C(65536));").expect("handle bound");
    let start = c.find("mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(0), UINT32_C(256));").expect("entry");
    assert!(limit < start, "{c}");
    assert!(c.contains("mk_rt_lock(&(v"), "{c}");
    let runtime = crate::Runtime { workers: 4, task_stack_kib: 512, max_handles: 1024 };
    let tuned = crate::emit::translation_unit_with(&program, Mode::Release, &[], None, &runtime).unwrap();
    assert!(tuned.contains("mk_rt_set_max_handles(UINT32_C(1024));"), "{tuned}");
    assert!(tuned.contains("mk_entry, &status, UINT32_C(4), UINT32_C(512));"), "{tuned}");
}

#[test]
fn programs_without_02_constructs_keep_their_bytes() {
    // The same 0.1 program as a 0.2 one would differ (restrict, analyses); a 0.1 program
    // takes none of the 0.2 paths.
    let p = super::program(
        r#"
        struct Counter { n: u64 }
        fn bump(x: &mut Counter) { x.n = x.n + 1; }
        fn main() uses io { let mut a = Counter { n: 1 }; bump(&mut a); print_uint(a.n); println(); }
    "#,
    );
    assert!(!crate::profile::uses_02(&p));
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit(&p, mode);
        for marker in ["restrict", "mk_u128", "MK_ATOMIC", "mk_heap_", "mk_rt_", "mk_drop_"] {
            assert!(!c.contains(marker), "{marker}\n{c}");
        }
    }
}

#[test]
fn libraries_refuse_partial_effectful_and_heap_typed_exports() {
    let modules = std::collections::BTreeSet::from(["lib".to_owned()]);
    let refuse = |func: Func| {
        let mut b = ProgramBuilder::new("exports");
        b.add_fn(func);
        let program = b.finish();
        let error = translation_unit(&program, Mode::Release, &[], Some(&modules)).expect_err("refused");
        assert_eq!(error.code, crate::C_REFUSED_EXPORT, "{error:?}");
        assert!(crate::emit::library_header(&program, &modules).is_err());
        error.message
    };
    let export = || {
        let mut f = FnBuilder::new("lib", "f", Ty::Unit);
        f.public();
        f
    };
    let mut heap_param = export();
    heap_param.param("v", Ty::Vec(bx(u8t())), ParamMode::Ref);
    assert!(refuse(heap_param.finish(vec![ret_unit()])).contains("own heap or runtime storage"));
    // Drop glue ignores a borrowed element, but a foreign caller must still build it.
    for (element, mode) in [
        (Ty::Vec(bx(u8t())), ParamMode::Ref),
        (Ty::Vec(bx(u8t())), ParamMode::RefMut),
        (Ty::Option(bx(Ty::Box(bx(u64t())))), ParamMode::Ref),
        (Ty::Atomic(bx(u64t())), ParamMode::Ref),
    ] {
        let mut elements = export();
        elements.param("v", Ty::Slice(bx(element)), mode);
        assert!(refuse(elements.finish(vec![ret_unit()])).contains("own heap or runtime storage"));
    }
    let mut network = export();
    network.uses(Effect::Net);
    assert!(refuse(network.finish(vec![ret_unit()])).contains("effect other than"));
    let mut partial = export().finish(vec![ret_unit()]);
    partial.partial = true;
    assert!(refuse(partial).contains("partial"));
}

#[test]
fn windows_targets_support_threads_and_console_programs() {
    let mut b = ProgramBuilder::new("threads");
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Thread);
    main_fn(&mut b, f, vec![]);
    let program = b.finish();
    assert!(crate::check_target(&program, crate::Target::X86_64Windows).is_ok());
    assert!(crate::check_target(&program, crate::Target::Arm64Windows).is_ok());
    assert!(crate::check_target(&program, crate::Target::Arm64AppleMacos).is_ok());
    assert!(crate::check_target(&program, crate::Target::Arm64LinuxMusl).is_ok());
    let plain = super::program("fn main() uses io { println(); }");
    assert!(crate::check_target(&plain, crate::Target::Arm64Windows).is_ok());
}

#[test]
fn windows_services_refuse_unavailable_libraries_before_emission() {
    for op in [HostOp::TlsClient, HostOp::ChachaSeal, HostOp::BlsSign] {
        let mut b = ProgramBuilder::new("unsupported");
        b.add_fn(intrinsic_func(Intrinsic::Host(op)));
        main_fn(&mut b, FnBuilder::new("main", "main", Ty::Unit), vec![]);
        let program = b.finish();
        for target in [crate::Target::X86_64Windows, crate::Target::Arm64Windows] {
            let error = crate::check_target_with_provider(&program, target, false).expect_err("requires external library");
            assert!(format!("{error:?}").contains(crate::C_NO_HOST_RUNTIME));
            assert_eq!(crate::check_target_with_provider(&program, target, true).is_ok(), Some(target) == crate::Target::native());
        }
        assert!(crate::check_target(&program, crate::Target::Arm64LinuxMusl).is_ok());
    }
}

/// L10b's runtime sources: in this crate once the lanes are merged, else the directory named
/// by `MAKOTO_RUNTIME_SRC` (for example an export of `lang/L10b-runtime`'s
/// `crates/makoto-cgen/src`). `None` skips the tests that need them.
fn runtime_sources() -> Option<PathBuf> {
    let in_crate = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
    if in_crate.join("rt_sched.c").exists() {
        return Some(in_crate);
    }
    std::env::var_os("MAKOTO_RUNTIME_SRC").map(PathBuf::from).filter(|dir| dir.join("rt_sched.c").exists())
}

#[cfg(not(windows))]
#[derive(Clone, Copy, Debug)]
enum Sanitizer {
    None,
    Address,
    Thread,
}

/// Compile `source` with the runtime units the scheduler tests of `tests/runtime/run.sh` link
/// (no TLS), with the same warning flags, and run it.
#[cfg(not(windows))]
fn on_runtime(source: &str, runtime: &std::path::Path, sanitizer: Sanitizer) -> Output {
    let dir = Directory::new();
    fs::write(dir.0.join("program.c"), source).unwrap();
    let arch = if cfg!(target_arch = "aarch64") { "arm64" } else { "x86_64" };
    let mut cc = Command::new("/usr/bin/clang");
    cc.current_dir(&dir.0).args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fwrapv", "-fno-strict-aliasing", "-g"]);
    cc.args(match sanitizer {
        Sanitizer::None => &["-O2"][..],
        Sanitizer::Address => &["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"][..],
        Sanitizer::Thread => &["-O1", "-fsanitize=thread", "-fno-omit-frame-pointer"][..],
    });
    cc.arg("program.c");
    for unit in ["rt_sched.c", "host_io.c", "host_net.c", &format!("rt_switch_{arch}.S")] {
        cc.arg(runtime.join(unit));
    }
    if cfg!(target_os = "linux") {
        cc.args(["-pthread", "-ldl"]);
    }
    let compiled = cc.args(["-o", "program"]).output().unwrap();
    assert!(compiled.status.success(), "clang ({sanitizer:?}): {}", String::from_utf8_lossy(&compiled.stderr));
    Command::new(dir.0.join("program"))
        .current_dir(&dir.0)
        .env("UBSAN_OPTIONS", "halt_on_error=1")
        .env("ASAN_OPTIONS", "halt_on_error=1")
        .env("TSAN_OPTIONS", "halt_on_error=1")
        .output()
        .unwrap()
}

#[test]
fn runtime_declarations_agree_with_rt_abi_h() {
    let Some(runtime) = runtime_sources() else {
        eprintln!("skipped: no runtime sources (set MAKOTO_RUNTIME_SRC)");
        return;
    };
    // A redeclaration with different types is an error, so this checks every entry point the
    // emitter declares against the header the runtime's units are compiled with.
    let mut unit = String::from("#include <stdint.h>\n#include \"rt_abi.h\"\n");
    unit.push_str(crate::tasks::RUNTIME_DECLARATIONS);
    unit.push_str(crate::tasks::LOCK_DECLARATIONS);
    unit.push_str(&crate::tasks::heap_declarations(crate::tasks::HeapSource::Runtime, false, ""));
    for op in HostOp::ALL.iter().filter(|op| op.needs_external_runtime()) {
        unit.push_str(&crate::emit::host_declaration(*op));
        unit.push('\n');
    }
    let dir = Directory::new();
    fs::write(dir.0.join("check.c"), &unit).unwrap();
    let out = test_clang()
        .current_dir(&dir.0)
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only", "-I"])
        .arg(&runtime)
        .arg("check.c")
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{unit}", String::from_utf8_lossy(&out.stderr));
}

fn contention_program() -> Program {
    use BinOp::*;
    let mutex = Ty::Mutex(bx(u64t()));
    let atomic = Ty::Atomic(bx(u64t()));
    let shared_mutex = Ty::Shared(bx(mutex.clone()));
    let shared_atomic = Ty::Shared(bx(atomic.clone()));
    let mut b = ProgramBuilder::new("contention");
    let mut bump = FnBuilder::new("main", "bump", u64t());
    let cell = bump.param("c", u64t(), ParamMode::RefMut);
    let t = bump.temp(u64t());
    let bump = b.add_fn(bump.finish(vec![let_(t, bin(Add, copy(cell), n64(1))), assign(pl(cell), copy(t)), ret(copy(t))]));
    let mut get = FnBuilder::new("main", "get", u64t());
    let cell = get.param("c", u64t(), ParamMode::RefMut);
    let get = b.add_fn(get.finish(vec![ret(copy(cell))]));
    let fetch_add = sync(&mut b, SyncOp::AtomicFetchAddWrap, &[u64t()]);
    let load = sync(&mut b, SyncOp::AtomicLoad, &[u64t()]);
    let yield_ = sync(&mut b, SyncOp::TaskYield, &[]);
    // worker(m, a, n): n times, bump the counter under the lock and add 1 to the atomic.
    let mut worker = FnBuilder::new("main", "worker", u64t());
    worker.uses(Effect::Alloc).uses(Effect::Thread);
    let m = worker.param("m", shared_mutex.clone(), ParamMode::Value);
    let a = worker.param("a", shared_atomic.clone(), ParamMode::Value);
    let n = worker.param("n", u64t(), ParamMode::Value);
    let i = worker.local_mut("i", u64t());
    let more = worker.local("more", Ty::Bool);
    let r = worker.local("r", u64t());
    let old = worker.local("old", u64t());
    let i1 = worker.local("i1", u64t());
    let worker = b.add_fn(worker.finish(vec![
        let_(i, use_(n64(0))),
        while_(
            vec![let_(more, bin(Lt, copy(i), copy(n)))],
            copy(more),
            vec![],
            vec![],
            vec![
                st(StmtKind::WithLock { dst: Some(r), mutex: at(m, vec![Proj::Deref]), callee: bump, args: vec![] }),
                call(Some(old), fetch_add, vec![Arg::Shared(at(a, vec![Proj::Deref])), val(n64(1))]),
                call(None, yield_, vec![]),
                let_(i1, bin(Add, copy(i), n64(1))),
                assign(pl(i), copy(i1)),
            ],
        ),
        st(StmtKind::Drop { place: pl(m) }),
        st(StmtKind::Drop { place: pl(a) }),
        ret(copy(n)),
    ]));
    let mutex_new = sync(&mut b, SyncOp::MutexNew, &[u64t()]);
    let atomic_new = sync(&mut b, SyncOp::AtomicNew, &[u64t()]);
    let new_mutex_cell = heap(&mut b, HeapOp::SharedTryNew, mutex);
    let new_atomic_cell = heap(&mut b, HeapOp::SharedTryNew, atomic.clone());
    let clone_mutex = heap(&mut b, HeapOp::SharedClone, Ty::Mutex(bx(u64t())));
    let clone_atomic = heap(&mut b, HeapOp::SharedClone, atomic);
    let join = sync(&mut b, SyncOp::TaskJoin, &[u64t()]);
    let task = Ty::Task(bx(u64t()));
    let mut f = FnBuilder::new("main", "main", Ty::Unit);
    f.uses(Effect::Io).uses(Effect::Alloc).uses(Effect::Thread);
    let m0 = f.local("m0", Ty::Mutex(bx(u64t())));
    let a0 = f.local("a0", Ty::Atomic(bx(u64t())));
    let om = f.local("om", Ty::Option(bx(shared_mutex.clone())));
    let oa = f.local("oa", Ty::Option(bx(shared_atomic.clone())));
    let sm = f.local("sm", shared_mutex.clone());
    let sa = f.local("sa", shared_atomic.clone());
    let total = f.local("total", u64t());
    let counted = f.local("counted", u64t());
    const TASKS: usize = 4;
    let mut spawns = Vec::new();
    let mut joins = Vec::new();
    for k in 0..TASKS {
        let cm = f.local(&format!("cm{k}"), shared_mutex.clone());
        let ca = f.local(&format!("ca{k}"), shared_atomic.clone());
        let ot = f.local(&format!("ot{k}"), Ty::Option(bx(task.clone())));
        let h = f.local(&format!("h{k}"), task.clone());
        let done = f.local(&format!("done{k}"), u64t());
        spawns.extend([
            call(Some(cm), clone_mutex, vec![Arg::Shared(pl(sm))]),
            call(Some(ca), clone_atomic, vec![Arg::Shared(pl(sa))]),
            st(StmtKind::Spawn { dst: ot, callee: worker, args: vec![mov(cm), mov(ca), n64(1000)] }),
        ]);
        joins.push(switch(
            mov(ot),
            vec![
                (Pattern::Some(Some(h)), vec![call(Some(done), join, vec![val(mov(h))])]),
                (Pattern::None, vec![]),
            ],
        ));
    }
    let inner = [
        spawns,
        joins,
        vec![
            st(StmtKind::WithLock { dst: Some(total), mutex: at(sm, vec![Proj::Deref]), callee: get, args: vec![] }),
            call(Some(counted), load, vec![Arg::Shared(at(sa, vec![Proj::Deref]))]),
        ],
        put(total),
        put(counted),
        vec![st(StmtKind::Drop { place: pl(sm) }), st(StmtKind::Drop { place: pl(sa) })],
    ]
    .concat();
    let body = vec![
        call(Some(m0), mutex_new, vec![val(n64(0))]),
        call(Some(a0), atomic_new, vec![val(n64(0))]),
        call(Some(om), new_mutex_cell, vec![val(mov(m0))]),
        call(Some(oa), new_atomic_cell, vec![val(mov(a0))]),
        switch(
            mov(om),
            vec![
                (
                    Pattern::Some(Some(sm)),
                    vec![switch(
                        mov(oa),
                        vec![(Pattern::Some(Some(sa)), inner), (Pattern::None, vec![st(StmtKind::Drop { place: pl(sm) })])],
                    )],
                ),
                (Pattern::None, vec![]),
            ],
        ),
    ];
    main_fn(&mut b, f, body);
    b.finish()
}

#[cfg(windows)]
#[test]
#[ignore = "requires pinned Windows Clang and LLD"]
fn windows_services_spawned_tasks_share_a_lock_and_an_atomic() {
    use crate::{HostLibraries, HostNeeds, HostPrefixes, Recipe, Target};
    let base = Recipe::for_target(Target::native().unwrap()).unwrap();
    let needs = HostNeeds::thread();
    let libs = HostLibraries::measure(needs, &HostPrefixes::from_environment()).unwrap();
    let inventory = libs.inventoried(needs, &base).unwrap();
    let recipe = base.with_services_runtime(inventory).unwrap();
    let program = contention_program();
    let config = crate::Runtime { workers: 4, task_stack_kib: 1024, max_handles: 65536 };
    for mode in [Mode::Checked, Mode::Release] {
        let dir = Directory::new();
        let c = crate::emit::translation_unit_with(&program, mode, &[], None, &config).unwrap();
        let artifact = crate::build(&c, &recipe, &dir.0).unwrap();
        let out = Command::new(&artifact.path).output().unwrap();
        assert!(out.status.success() && out.stderr.is_empty(), "{mode:?}: {out:?}");
        assert_eq!(out.stdout, b"4000\n4000\n", "{mode:?}");
    }
}

#[cfg(not(windows))]
#[test]
fn spawned_tasks_share_a_lock_and_an_atomic_on_the_real_runtime() {
    let Some(runtime) = runtime_sources() else {
        eprintln!("skipped: no runtime sources (set MAKOTO_RUNTIME_SRC)");
        return;
    };
    let program = contention_program();
    // Sanitizers need deeper task stacks, as in tests/runtime/run.sh.
    let config = crate::Runtime { workers: 4, task_stack_kib: 1024, max_handles: 65536 };
    for mode in [Mode::Checked, Mode::Release] {
        let c = crate::emit::translation_unit_with(&program, mode, &[], None, &config).unwrap();
        for sanitizer in [Sanitizer::None, Sanitizer::Address, Sanitizer::Thread] {
            let out = on_runtime(&c, &runtime, sanitizer);
            assert_eq!(
                (out.status.code(), String::from_utf8_lossy(&out.stdout).as_ref()),
                (Some(0), "4000\n4000\n"),
                "{mode:?} {sanitizer:?}\n{}\n{c}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}

#[test]
fn test_suites_take_the_runtime_values_and_0_1_suites_keep_their_bytes() {
    let tuned = crate::Runtime { workers: 3, task_stack_kib: 512, max_handles: 1024 };
    // A 0.1 suite does not run under the host runtime: the values change nothing.
    let p = super::program("#[test]\nfn t() uses io { println(); }\nfn main() {}");
    let case = super::function(&p, "t");
    assert_eq!(
        crate::emit_test_suite_with_runtime(&p, &[case], &tuned).unwrap(),
        crate::emit_test_suite(&p, &[case]).unwrap()
    );
    // A 0.2 suite with `thread` runs its selected case as the root task. The validator still
    // refuses 0.2 Core, so this calls the emitter directly, as the public function does.
    let mut b = ProgramBuilder::new("suite");
    let workers = sync(&mut b, SyncOp::RuntimeWorkers, &[]);
    let mut t = FnBuilder::new("main", "t", Ty::Unit);
    t.test().uses(Effect::Thread);
    let n = t.local("n", Ty::Int(IntTy::U32));
    let t = b.add_fn(t.finish(vec![call(Some(n), workers, vec![]), ret_unit()]));
    main_fn(&mut b, FnBuilder::new("main", "main", Ty::Unit), vec![]);
    let program = b.finish();
    let c = crate::emit::translation_unit_with(&program, Mode::Checked, &[t], None, &tuned).unwrap();
    assert!(c.contains(&format!("case 0: (void)mk_fn{}(); break;", t.0)), "{c}");
    assert!(c.contains("if (selected >= 1) return 2;"), "{c}");
    let limit = c.find("mk_rt_set_max_handles(UINT32_C(1024));").expect("handle bound");
    let start = c.find("mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(3), UINT32_C(512));").expect("entry");
    assert!(limit < start, "{c}");
}

/// D-212: a `#[clear_registers]` function is emitted never inlined, with clang's
/// `zero_call_used_regs("all")`, after a guard that stops the build on a compiler or target
/// that cannot honour it. The program computes and prints the same in every build.
#[test]
fn cleared_registers_change_only_the_definition_attributes() {
    let source = "#[clear_registers] fn secret(x: u64, depth: u8) -> u64 decreases depth {
            if depth > 0 { return secret(x, depth - 1); }
            let w: u128 = (x as u128) * (x as u128);
            ((w >> 3) as u64) ^ 0x5a5a
        }
        fn main() uses io { let y: u64 = secret(1234567, 1); print_uint(y); println(); }";
    let program = |text: &str| {
        let options = makoto_front::Options { package: "clearing".into(), granted: None };
        makoto_front::check_linked_package_as(
            makoto_front::LanguageProfile::V0_2, &[("src/main.mkt", text.as_bytes())], &options, &[],
        ).unwrap_or_else(|e| panic!("{e:?}")).program
    };
    let marked = program(source);
    // Blanks of the same length keep every span, so checked fault messages are equal.
    let plain = program(&source.replace("#[clear_registers] ", &" ".repeat("#[clear_registers] ".len())));
    let id = super::function(&marked, "secret");
    assert!(marked.fns[id.index()].clear_registers);
    let expected = format!("{}\n", ((1234567u128 * 1234567) >> 3) as u64 ^ 0x5a5a);
    both(&marked, &[], &expected);
    both(&plain, &[], &expected);
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit(&marked, mode);
        let definition = format!("{}uint64_t mk_fn{}(", crate::emit::CLEAR_REGISTERS, id.0);
        // The declaration and the definition, nothing else.
        assert_eq!(c.matches(&definition).count(), 2, "{mode:?}\n{c}");
        assert_eq!(c.matches(crate::emit::CLEAR_REGISTERS_GUARD).count(), 1, "{mode:?}");
        let unguarded = c.replace(crate::emit::CLEAR_REGISTERS_GUARD, "");
        assert_eq!(unguarded.matches("zero_call_used_regs").count(), 2, "{mode:?}: the two signatures\n{c}");
        let p = emit(&plain, mode);
        assert!(!p.contains("zero_call_used_regs") && !p.contains("noinline"), "{mode:?}");
        // Apart from the guard and the storage of `secret`, the units are the same.
        let normalized = c
            .replace(crate::emit::CLEAR_REGISTERS_GUARD, "")
            .replace(crate::emit::CLEAR_REGISTERS, "static ");
        assert_eq!(normalized, p, "{mode:?}");
    }
}
