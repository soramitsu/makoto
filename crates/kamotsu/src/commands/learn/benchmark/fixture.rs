//! Build a typed C fixture using the internal carriers of makoto-cgen/layout.rs.
//! Only checked C export names, numeric indices, integer constants and fixed
//! syntax enter the harness. Shared owners are materialized as static storage.
use super::super::rows::Rows;
use super::{Case, StateCase};
use makoto_core::{FnId, Func, IntTy, ParamMode, Program, Ty, TypeDef};
use makoto_interp::Value;
use num_bigint::{BigInt, Sign};
use std::fmt::Write;

fn carrier(t: &Ty) -> Result<String, String> {
    Ok(match t {
        Ty::Unit => "mk_unit".into(),
        Ty::Bool => "uint8_t".into(),
        Ty::Int(i) if i.is_wide() => "mk_u128".into(),
        Ty::Int(i) => format!("uint{}_t", i.bits()),
        Ty::BigInt | Ty::BigUint => "mk_big".into(),
        Ty::Struct(id) => format!("mk_s{}", id.0),
        Ty::Enum(id) => format!("mk_e{}", id.0),
        Ty::Array(elem, n) => format!("mk_a{n}_{}", carrier(elem)?),
        Ty::Slice(elem) => format!("mk_slice_{}", carrier(elem)?),
        Ty::Box(inner) => format!("mk_box_{}", carrier(inner)?),
        Ty::Vec(elem) => format!("mk_vec_{}", carrier(elem)?),
        Ty::Option(inner) if matches!(inner.as_ref(), Ty::Box(_)) => carrier(inner)?,
        Ty::Option(inner) => format!("mk_opt_{}", carrier(inner)?),
        _ => return Err(format!("no native benchmark carrier for {t:?}")),
    })
}

// The library emitter uses malloc/realloc for owned vectors. Byte rows
// have no drop glue, so one free releases the complete returned value.
// A Result's inactive union arm must never be inspected or destroyed.
fn vector_helpers(rows: Rows) -> (String, String) {
    let (path, check_tag, has_value) = if rows.fallible() {
        (
            ".u.v0.f0",
            "if (a.tag || b.tag) return 0;",
            "!learn_results[i].tag && ",
        )
    } else {
        ("", "", "")
    };

    // The emitter asserts zero padding for arrays. Capacity may differ
    // between implementations and an empty result may have a null pointer.
    let check = format!(
        "{check_tag}
        if (a{path}.len != b{path}.len || a{path}.len > a{path}.cap) return 0;
        if (a{path}.len && (!a{path}.ptr || memcmp(a{path}.ptr, b{path}.ptr,
            a{path}.len * sizeof(*a{path}.ptr)) != 0)) return 0;"
    );
    let cleanup = format!(
        "#define LEARN_RELEASE_ROW(i) learn_release_vector(i)
        static void learn_release_vector(size_t i) {{
            if ({has_value}learn_results[i]{path}.cap) free(learn_results[i]{path}.ptr);
        }}"
    );
    (check, cleanup)
}

// Walk logical fields only. Nested arrays use loops instead of expanding
// every slot into C expressions. Never read padding or an inactive payload.
fn result_check(p: &Program, t: &Ty, path: &str) -> Result<String, String> {
    let mut check = String::new();
    emit_check(p, t, path, 0, &mut check)?;
    Ok(check)
}

fn emit_check(
    p: &Program,
    t: &Ty,
    path: &str,
    depth: usize,
    code: &mut String,
) -> Result<(), String> {
    if depth > 64 || code.len() > 1 << 20 {
        return Err("native benchmark comparison exceeds the size or nesting limit".into());
    }
    let next = depth + 1;
    match t {
        Ty::Unit | Ty::Array(_, 0) => {}
        Ty::Bool | Ty::Int(_) => {
            writeln!(code, "if (a{path} != b{path}) return 0;").unwrap();
        }
        Ty::Array(elem, n) => {
            writeln!(code, "for (size_t j{depth}=0;j{depth}<{n};++j{depth}) {{").unwrap();
            emit_check(p, elem, &format!("{path}.data[j{depth}]"), next, code)?;
            code.push_str("}\n");
        }
        Ty::Struct(id) => {
            let TypeDef::Struct(s) = p.ty(*id) else {
                return Err("expected record".into());
            };
            for (i, f) in s.fields.iter().enumerate() {
                emit_check(p, &f.ty, &format!("{path}.f{i}"), next, code)?;
            }
        }
        Ty::Option(inner) => {
            writeln!(code, "if (a{path}.tag != b{path}.tag) return 0;").unwrap();
            writeln!(code, "if (a{path}.tag) {{").unwrap();
            emit_check(p, inner, &format!("{path}.value"), next, code)?;
            code.push_str("}\n");
        }
        Ty::Enum(id) => {
            let TypeDef::Enum(e) = p.ty(*id) else {
                return Err("expected enum".into());
            };
            writeln!(code, "if (a{path}.tag != b{path}.tag) return 0;").unwrap();
            writeln!(code, "switch (a{path}.tag) {{").unwrap();
            for tag in 0..e.variants.len() {
                writeln!(code, "case {tag}:").unwrap();
                for (i, field) in e.payload(tag as u32).iter().enumerate() {
                    emit_check(p, field, &format!("{path}.u.v{tag}.f{i}"), next, code)?;
                }
                code.push_str("break;\n");
            }
            code.push_str("default: return 0;\n}\n");
        }
        _ => return Err("native benchmarks need a plain result".into()),
    }
    Ok(())
}

struct Storage<'a> {
    p: &'a Program,
    globals: String,
    cells: usize,
}

fn wide_literal(bits: u128) -> String {
    let hi = bits >> 64;
    let lo = bits & u128::from(u64::MAX);
    format!("(((mk_u128)UINT64_C({hi}) << 64) | UINT64_C({lo}))")
}

impl Storage<'_> {
    const MAX_CELLS: usize = 1 << 20;

    // Match makoto-cgen's bigint.h. Word-sized values are inline, including
    // INT64_MIN. Larger literals have immutable limbs and a zero reference
    // count, so calls can borrow them repeatedly without allocating.
    fn big_literal(&mut self, x: &BigInt) -> Result<String, String> {
        if let Ok(word) = i64::try_from(x) {
            return Ok(if word == i64::MIN {
                "{.small=INT64_MIN}".into()
            } else {
                format!("{{.small=INT64_C({word})}}")
            });
        }
        let limbs = x.iter_u64_digits();
        let len = limbs.len();
        if len > Self::MAX_CELLS - self.cells {
            return Err("native benchmark fixture exceeds the storage limit".into());
        }
        self.cells += len;
        let name = format!("learn_big{}", self.cells);
        write!(self.globals, "static const uint64_t {name}_limbs[] = {{").unwrap();
        for limb in limbs {
            write!(self.globals, "UINT64_C({limb}),").unwrap();
        }
        writeln!(
            self.globals,
            "}};\nstatic struct mk_big_value {name} = {{0,{len},{name}_limbs}};"
        )
        .unwrap();
        let sign = if x.sign() == Sign::Minus { -1 } else { 1 };
        Ok(format!("{{.small={sign},.p=&{name}}}"))
    }

    fn literal(&mut self, ty: &Ty, value: &Value, depth: usize) -> Result<String, String> {
        self.cells += 1;
        if self.cells > Self::MAX_CELLS || depth > 384 {
            return Err("native benchmark fixture exceeds the storage or nesting limit".into());
        }
        let next = depth + 1;
        match (ty, value) {
            (Ty::Unit, Value::Unit) => Ok("{0}".into()),
            (Ty::Bool, Value::Bool(b)) => Ok(u8::from(*b).to_string()),
            (Ty::Int(i), Value::Int(x, t)) if i == t && i.contains(*x) => {
                // Signed inputs use the unsigned bit pattern in generated C.
                if i.is_wide() {
                    return Ok(wide_literal(*x as u128));
                }
                let bits = (*x as u128) & ((1u128 << i.bits()) - 1);
                Ok(format!("UINT64_C({bits})"))
            }
            (Ty::Int(IntTy::U128), Value::Big(x, IntTy::U128)) => u128::try_from(&**x)
                .map(wide_literal)
                .map_err(|_| "native benchmark value out of range for u128".into()),
            (Ty::BigInt, Value::BigInt(x, false)) => self.big_literal(x),
            (Ty::BigUint, Value::BigInt(x, true)) if x.sign() != Sign::Minus => self.big_literal(x),
            (Ty::Struct(t), Value::Struct(u, xs)) if t == u => {
                let TypeDef::Struct(record) = self.p.ty(*t) else {
                    return Err("expected a record".into());
                };
                if record.fields.len() != xs.len() {
                    return Err("wrong native record field count".into());
                }
                let fields = record
                    .fields
                    .iter()
                    .zip(xs)
                    .map(|(f, x)| self.literal(&f.ty, x, next))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(braces(fields))
            }
            (Ty::Array(elem, n), Value::Array(xs)) if *n as usize == xs.len() => {
                let body = self.elements(elem, xs, next)?;
                Ok(if xs.is_empty() {
                    body
                } else {
                    format!("{{{body}}}")
                })
            }
            (Ty::Option(inner), Value::Option(Some(x))) => {
                let payload = self.literal(inner, x, next)?;
                Ok(if matches!(inner.as_ref(), Ty::Box(_)) {
                    payload
                } else {
                    format!("{{1,{payload}}}")
                })
            }
            (Ty::Option(inner), Value::Option(None)) => {
                Ok(if matches!(inner.as_ref(), Ty::Box(_)) {
                    "NULL"
                } else {
                    "{0}"
                }
                .into())
            }
            (Ty::Box(inner), Value::Box(x)) => {
                let name = format!("learn_box{}", self.cells);
                let payload = self.literal(inner, x, next)?;
                writeln!(
                    self.globals,
                    "static {} {name} = {payload};",
                    carrier(inner)?
                )
                .unwrap();
                Ok(format!("&{name}"))
            }
            (Ty::Slice(elem), Value::Array(xs)) => self.buffer(elem, xs, None, next),
            (Ty::Vec(elem), Value::Vec(xs, cap)) => self.buffer(elem, xs, Some(*cap), next),
            (Ty::Enum(t), Value::Enum(u, tag)) if t == u && ty.is_copy(self.p) => {
                self.variant(*t, *tag, &[], next)
            }
            (Ty::Enum(t), Value::Variant(u, tag, fields))
                if t == u
                    && !fields.is_empty()
                    && (ty.is_copy(self.p) || (*tag == 0 && Rows::read(self.p, ty).is_some())) =>
            {
                self.variant(*t, *tag, fields, next)
            }
            _ => Err(format!("value does not match native benchmark type {ty:?}")),
        }
    }

    fn variant(
        &mut self,
        id: makoto_core::TypeId,
        tag: u32,
        fields: &[Value],
        depth: usize,
    ) -> Result<String, String> {
        let TypeDef::Enum(e) = self.p.ty(id) else {
            return Err("expected enum".into());
        };
        if tag as usize >= e.variants.len() || e.payload(tag).len() != fields.len() {
            return Err("invalid native benchmark enum variant".into());
        }
        let mut init = format!("{{.tag={tag}");
        for (j, (ty, value)) in e.payload(tag).iter().zip(fields).enumerate() {
            write!(init, ",.u.v{tag}.f{j}={}", self.literal(ty, value, depth)?).unwrap();
        }
        init.push('}');
        Ok(init)
    }

    fn elements(&mut self, elem: &Ty, xs: &[Value], depth: usize) -> Result<String, String> {
        let values = xs
            .iter()
            .map(|x| self.literal(elem, x, depth))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(braces(values))
    }

    fn buffer(
        &mut self,
        elem: &Ty,
        xs: &[Value],
        capacity: Option<u64>,
        depth: usize,
    ) -> Result<String, String> {
        let name = format!("learn_buf{}", self.cells);
        let n = xs.len();
        let cap = capacity.unwrap_or(n as u64);
        if cap < n as u64 || cap > 65535 {
            return Err("invalid native benchmark buffer capacity".into());
        }
        let init = self.elements(elem, xs, depth)?;
        // A zero-length slice still points at a valid object.
        writeln!(
            self.globals,
            "static {} {name}[{}] = {init};",
            carrier(elem)?,
            cap.max(1)
        )
        .unwrap();
        Ok(if capacity.is_some() {
            format!("{{{name},{n},{cap}}}")
        } else {
            format!("{{{name},{n}}}")
        })
    }
}

fn braces(values: Vec<String>) -> String {
    if values.is_empty() {
        "{0}".to_string()
    } else {
        format!("{{{}}}", values.join(","))
    }
}

fn signature(f: &Func) -> Vec<(ParamMode, &Ty)> {
    f.params
        .iter()
        .map(|arg| (arg.mode, &f.locals[arg.local.index()].ty))
        .collect()
}

struct Row<'a> {
    args: &'a [Value],
    teacher: &'a Value,
    candidate: &'a Value,
    after: Option<[&'a [Option<Value>]; 2]>,
}

pub(super) fn generate(
    p: &Program,
    teacher: FnId,
    target: FnId,
    cases: &[Case],
) -> Result<String, String> {
    let rows = cases.iter().map(|c| Row {
        args: &c.args,
        teacher: &c.expected_teacher,
        candidate: &c.expected_target,
        after: None,
    });
    generate_rows(p, teacher, target, rows, false, false)
}

pub(super) fn generate_state(
    p: &Program,
    teacher: FnId,
    target: FnId,
    cases: &[StateCase],
) -> Result<String, String> {
    let rows = cases.iter().map(|c| Row {
        args: &c.args,
        teacher: &c.expected,
        candidate: &c.expected,
        after: Some([&c.referents, &c.referents]),
    });
    generate_rows(p, teacher, target, rows, true, false)
}

pub(super) fn generate_pair(
    p: &Program,
    teacher: FnId,
    target: FnId,
    left: &[StateCase],
    right: &[StateCase],
) -> Result<String, String> {
    if left.len() != right.len() || left.iter().zip(right).any(|(a, b)| a.args != b.args) {
        return Err("native comparison needs identical input rows".into());
    }
    let state = p
        .func(teacher)
        .params
        .iter()
        .any(|a| a.mode == ParamMode::RefMut);
    let rows = left.iter().zip(right).map(|(a, b)| Row {
        args: &a.args,
        teacher: &a.expected,
        candidate: &b.expected,
        after: state.then_some([&a.referents, &b.referents]),
    });
    generate_rows(p, teacher, target, rows, state, true)
}

fn generate_rows<'a>(
    p: &Program,
    teacher: FnId,
    target: FnId,
    cases: impl ExactSizeIterator<Item = Row<'a>>,
    state: bool,
    refinement: bool,
) -> Result<String, String> {
    // Existing full-state proofs use a single shared table. Preserve its
    // storage budget and check every mutable argument as before.
    let shared = state && !refinement;
    let rows = cases.len();
    let a = p.func(teacher);
    let b = p.func(target);
    let params = signature(a);
    let vector = Rows::read(p, &a.ret);
    if params.is_empty()
        || params != signature(b)
        || a.ret != b.ret
        || (!a.ret.is_copy(p) && vector.is_none())
    {
        return Err(
            "native benchmarks require matching signatures with a copyable or byte vector result"
                .into(),
        );
    }
    if state
        && (vector.is_some()
            || !params.iter().any(|(m, _)| *m == ParamMode::RefMut)
            || params.iter().any(|(_, ty)| !ty.is_copy(p)))
    {
        return Err("native state benchmarks need mutable inputs and Copy types".into());
    }
    let mut members = String::new();
    let mut args = vec![];
    let mut state_check = String::new();
    for (j, (mode, ty)) in params.iter().enumerate() {
        let borrow = match mode {
            ParamMode::Ref => "&",
            ParamMode::RefMut if state => {
                state_check.push_str(&result_check(p, ty, &format!("->f{j}"))?);
                "&"
            }
            ParamMode::Value if ty.is_copy(p) => "",
            _ => {
                return Err(
                    "native benchmark inputs must be copyable values or shared loans".into(),
                )
            }
        };
        writeln!(members, "    {} f{j};", carrier(ty)?).unwrap();
        args.push(format!("{borrow}learn_inputs[i].f{j}"));
    }
    let args = args.join(",");
    let ret = carrier(&a.ret)?;
    let (eq, cleanup) = match vector {
        Some(v) => vector_helpers(v),
        None if !state && !refinement && matches!(a.ret, Ty::BigInt | Ty::BigUint) => (
            "if (mk_big_cmp(a, b) != 0) return 0;".into(),
            "#define LEARN_RELEASE_ROW(i) mk_big_release(learn_results[i])".into(),
        ),
        None => (result_check(p, &a.ret, "")?, String::new()),
    };
    let mut storage = Storage {
        p,
        globals: String::new(),
        cells: 0,
    };
    let mut inputs = String::new();
    let mut teachers = String::new();
    let mut candidates = String::new();
    let mut final_states = [String::new(), String::new()];
    for case in cases {
        if case.args.len() != params.len() {
            return Err("wrong native benchmark arity".into());
        }
        let fields = params
            .iter()
            .zip(case.args)
            .map(|((_, t), x)| storage.literal(t, x, 0))
            .collect::<Result<Vec<_>, _>>()?;
        writeln!(inputs, "{},", braces(fields)).unwrap();
        writeln!(teachers, "{},", storage.literal(&a.ret, case.teacher, 0)?).unwrap();
        if !shared {
            writeln!(
                candidates,
                "{},",
                storage.literal(&b.ret, case.candidate, 0)?
            )
            .unwrap();
        }
        for (table, after) in final_states
            .iter_mut()
            .take(if shared { 1 } else { 2 })
            .zip(case.after.into_iter().flatten())
        {
            if after.len() != params.len() {
                return Err("wrong native benchmark post-state arity".into());
            }
            let mut fields = vec![];
            for (j, ((mode, ty), referent)) in params.iter().zip(after).enumerate() {
                if (*mode == ParamMode::RefMut) != referent.is_some() {
                    return Err(format!(
                        "wrong native benchmark post-state for argument {j}"
                    ));
                }
                if let Some(x) = referent {
                    fields.push(format!(".f{j}={}", storage.literal(ty, x, 0)?));
                }
            }
            writeln!(table, "{},", braces(fields)).unwrap();
        }
    }
    let globals = storage.globals;
    let tables = if state {
        let [left, right] = final_states;
        let (after, side) = if shared {
            (format!("{{ {left} }}"), "0")
        } else {
            (format!("{{ {left} }}, {{ {right} }}"), "side")
        };
        format!(
            r#"static const learn_row learn_initial[LEARN_ROWS] = {{ {inputs} }};
static const learn_row learn_after[][LEARN_ROWS] = {{ {after} }};
#ifndef LEARN_ABI
static learn_row learn_inputs[LEARN_ROWS];
#endif
static int learn_state_equal(const learn_row *a, const learn_row *b) {{ {state_check} return 1; }}
#define LEARN_RESET() memcpy(learn_inputs, learn_initial, sizeof(learn_inputs))
#define LEARN_STATE_EQUAL(i) learn_state_equal(&learn_inputs[i], &learn_after[{side}][i])"#
        )
    } else {
        format!("static learn_row learn_inputs[LEARN_ROWS] = {{ {inputs} }};")
    };
    let answers = if shared {
        format!(
            r#"static const {ret} learn_answers[LEARN_ROWS] = {{ {teachers} }};
static const {ret} *const learn_expected[2] = {{ learn_answers, learn_answers }};"#
        )
    } else {
        format!(
            r#"static const {ret} learn_expected[2][LEARN_ROWS] = {{
    {{ {teachers} }},
    {{ {candidates} }}
}};"#
        )
    };
    // Use the public ABI for mutable transitions and refinement. The volatile
    // pointer prevents Clang from specializing a call for the fixture contents.
    let functions = if state || refinement {
        let left = makoto_cgen::public_symbol(&p.package, &a.name);
        let right = makoto_cgen::public_symbol(&p.package, &b.name);
        format!(
            r#"#ifdef LEARN_ABI
#define LEARN_LEFT_NAME "{left}"
#define LEARN_RIGHT_NAME "{right}"
static __typeof__(&{left}) learn_left;
static __typeof__(&{right}) learn_right;
#else
static __typeof__(&{left}) volatile learn_left = &{left};
static __typeof__(&{right}) volatile learn_right = &{right};
#endif
#define LEARN_APPLY(step, i) step({args})
#define LEARN_TEACHER(i) learn_left({args})
#define LEARN_CANDIDATE(i) learn_right({args})"#
        )
    } else {
        format!(
            r#"#define LEARN_TEACHER(i) mk_fn{}({args})
#define LEARN_CANDIDATE(i) mk_fn{}({args})"#,
            teacher.0, target.0
        )
    };
    Ok(format!(
        r#"
#include <stdlib.h>
#include <string.h>
{globals}
#define LEARN_ROWS {rows}
#define LEARN_PAIRS {pairs}
#define LEARN_WARMUPS {warmup}
#define LEARN_CALL_LIMIT {limit}
typedef struct {{
{members}}} learn_row;
{tables}
{answers}
#ifdef LEARN_ABI
typedef {ret} learn_result;
#else
static {ret} learn_results[LEARN_ROWS];
#endif
static int learn_equal({ret} a, {ret} b) {{ {eq} return 1; }}
{cleanup}
{functions}
"#,
        pairs = super::PAIRS,
        warmup = super::WARMUP_PAIRS,
        limit = super::CALL_LIMIT,
    ))
}
