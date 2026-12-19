//! Build a typed C fixture using the internal carriers of makoto-cgen/layout.rs.
//! Only numeric indices, integer constants and fixed syntax enter the generated
//! harness. Runtime owners are materialized as static storage behind shared loans.
use super::Case;
use makoto_core::{FnId, Func, ParamMode, Program, Ty, TypeDef};
use makoto_interp::Value;
use std::fmt::Write;

fn carrier(t: &Ty) -> Result<String, String> {
    Ok(match t {
        Ty::Bool => "uint8_t".into(),
        Ty::Int(i) if !i.is_wide() => format!("uint{}_t", i.bits()),
        Ty::Struct(id) => format!("mk_s{}", id.0),
        Ty::Array(elem, n) => format!("mk_a{n}_{}", carrier(elem)?),
        Ty::Slice(elem) => format!("mk_slice_{}", carrier(elem)?),
        Ty::Box(inner) => format!("mk_box_{}", carrier(inner)?),
        Ty::Vec(elem) => format!("mk_vec_{}", carrier(elem)?),
        Ty::Option(inner) if matches!(inner.as_ref(), Ty::Box(_)) => carrier(inner)?,
        Ty::Option(inner) => format!("mk_opt_{}", carrier(inner)?),
        _ => return Err(format!("no native benchmark carrier for {t:?}")),
    })
}

// Compare active fields individually. Padding and uninitialized None payloads
// are never observed. Output shapes are already bounded by the learner.
fn comparison(p: &Program, t: &Ty, path: &str) -> Result<String, String> {
    match t {
        Ty::Int(_) | Ty::Bool => Ok(format!("(a{path} == b{path})")),
        Ty::Struct(id) => {
            let TypeDef::Struct(record) = p.ty(*id) else {
                return Err("expected a record".into());
            };
            join_checks(
                record
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| comparison(p, &f.ty, &format!("{path}.f{i}"))),
            )
        }
        Ty::Array(elem, n) => {
            join_checks((0..*n).map(|i| comparison(p, elem, &format!("{path}.data[{i}]"))))
        }
        Ty::Option(inner) => {
            let cmp = comparison(p, inner, &format!("{path}.value"))?;
            Ok(format!(
                "(a{path}.tag == b{path}.tag && (!a{path}.tag || ({cmp})))"
            ))
        }
        _ => Err("native benchmarks need a plain result".into()),
    }
}

fn join_checks(items: impl Iterator<Item = Result<String, String>>) -> Result<String, String> {
    let checks = items.collect::<Result<Vec<_>, _>>()?;
    Ok(if checks.is_empty() {
        "1".to_string()
    } else {
        checks.join(" && ")
    })
}

struct Storage<'a> {
    p: &'a Program,
    globals: String,
    cells: usize,
}

impl Storage<'_> {
    fn literal(&mut self, ty: &Ty, value: &Value, depth: usize) -> Result<String, String> {
        self.cells += 1;
        if self.cells > (1 << 20) || depth > 384 {
            return Err("native benchmark fixture exceeds the storage or nesting limit".into());
        }
        let next = depth + 1;
        match (ty, value) {
            (Ty::Bool, Value::Bool(b)) => Ok(u8::from(*b).to_string()),
            (Ty::Int(i), Value::Int(x, t))
                if i == t && !i.is_wide() && ((*i).min()..=(*i).max()).contains(x) =>
            {
                // Signed inputs use the unsigned bit pattern in generated C.
                let bits = (*x as u128) & ((1u128 << i.bits()) - 1);
                Ok(format!("UINT64_C({bits})"))
            }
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
            _ => Err(format!("value does not match native benchmark type {ty:?}")),
        }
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

pub(super) fn generate(
    p: &Program,
    teacher: FnId,
    target: FnId,
    cases: &[Case],
) -> Result<String, String> {
    let a = p.func(teacher);
    let b = p.func(target);
    let params = signature(a);
    if params.is_empty() || params != signature(b) || a.ret != b.ret || !a.ret.is_copy(p) {
        return Err("native benchmarks require matching signatures with a copyable result".into());
    }
    let mut members = String::new();
    let mut args = vec![];
    for (j, (mode, ty)) in params.iter().enumerate() {
        let borrow = match mode {
            ParamMode::Ref => "&",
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
    let eq = comparison(p, &a.ret, "")?;
    let mut storage = Storage {
        p,
        globals: String::new(),
        cells: 0,
    };
    let mut inputs = String::new();
    let mut teachers = String::new();
    let mut candidates = String::new();
    for case in cases {
        if case.args.len() != params.len() {
            return Err("wrong native benchmark arity".into());
        }
        let fields = params
            .iter()
            .zip(&case.args)
            .map(|((_, t), x)| storage.literal(t, x, 0))
            .collect::<Result<Vec<_>, _>>()?;
        writeln!(inputs, "{},", braces(fields)).unwrap();
        writeln!(
            teachers,
            "{},",
            storage.literal(&a.ret, &case.expected_teacher, 0)?
        )
        .unwrap();
        writeln!(
            candidates,
            "{},",
            storage.literal(&b.ret, &case.expected_target, 0)?
        )
        .unwrap();
    }
    let globals = storage.globals;
    Ok(format!(
        r#"
{globals}
#define LEARN_ROWS {rows}
#define LEARN_PAIRS {pairs}
#define LEARN_WARMUPS {warmup}
#define LEARN_CALL_LIMIT {limit}
static struct {{
{members}}} learn_inputs[LEARN_ROWS] = {{
{inputs}}};
static {ret} learn_results[LEARN_ROWS];
static const {ret} learn_expected[2][LEARN_ROWS] = {{
    {{ {teachers} }},
    {{ {candidates} }}
}};
static int learn_equal({ret} a, {ret} b) {{ return {eq}; }}
#define LEARN_TEACHER(i) mk_fn{teacher}({args})
#define LEARN_CANDIDATE(i) mk_fn{target}({args})
"#,
        rows = cases.len(),
        pairs = super::PAIRS,
        warmup = super::WARMUP_PAIRS,
        limit = super::CALL_LIMIT,
        teacher = teacher.0,
        target = target.0
    ))
}
