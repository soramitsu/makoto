//! Add a public declaration in the output snapshot only. A new interface
//! is fixed before trying bodies, just like an existing sealed target.
use super::{numeric::Numeric, options::Task, Fit, Options, WorkDir};
use makoto_base::{FileId, Span};
use makoto_core::{IntTy, QName};
use makoto_syntax::ast::{BinaryOp, ClauseKind, ExprKind, FileRole, FnItem, ItemKind};
use makoto_syntax::lexer::{lex, Kw, TokenKind};
use ofuda::{Policy, Snapshot};
use std::fmt::Write;
use std::{fs, io};

/// `big` selects the language and proof profile with arbitrary precision.
pub(super) fn library(module: &str, big: bool) -> io::Result<WorkDir> {
    let dir = WorkDir::create(&std::env::temp_dir())?;
    let (language, profile) = if big {
        ("0.2.0", crate::native_proof::PROFILE_4)
    } else {
        (
            crate::identity::MAKOTO_VERSION,
            crate::native_proof::PROFILE,
        )
    };
    let manifest = format!(
        "[package]\nname = \"learned\"\nversion = \"0.1.0\"\nedition = \"2027\"\n\n\
         [toolchain]\nmakoto = \"{language}\"\nproof_profile = \"{profile}\"\n\n\
         [library]\nmodules = [\"{module}\"]\n"
    );
    fs::write(dir.path().join("Kamotsu.toml"), manifest)?;
    fs::create_dir(dir.path().join("src"))?;
    fs::write(dir.path().join(format!("src/{module}.mkt")), "")?;
    Ok(dir)
}

pub(super) struct Addition {
    implementation: String,
    spec: String,
    pub(super) contract: &'static str,
}

impl Addition {
    pub(super) fn append(&self, source: &Snapshot, target: &QName) -> Result<Snapshot, String> {
        let implementation = format!("src/{}.mkt", target.module);
        let spec = format!("src/{}.spec.mkt", target.module);
        let mut files: std::collections::BTreeMap<_, _> = source
            .paths()
            .map(|path| (path.to_owned(), source.get(path).unwrap().to_vec()))
            .collect();
        for (path, text) in [(implementation, &self.implementation), (spec, &self.spec)] {
            let file = files.entry(path).or_default();
            if !file.is_empty() {
                if !file.ends_with(b"\n") {
                    file.push(b'\n');
                }
                file.push(b'\n');
            }
            file.extend_from_slice(text.trim_end().as_bytes());
            file.push(b'\n');
        }
        Snapshot::from_files(files, None)
            .map_err(|_| "invalid source inventory for generated function".into())
    }
}

pub(super) fn from_examples(
    options: &Options,
    numeric: &Numeric,
    inputs: &[Option<IntTy>],
    outputs: &[Option<IntTy>],
    policy: &Policy,
) -> Result<Addition, String> {
    let ty = |t: Option<IntTy>| t.map_or("bool", IntTy::name);
    let params: Vec<_> = inputs
        .iter()
        .enumerate()
        .map(|(i, &t)| format!("x{i}: {}", ty(t)))
        .collect();
    let result = if outputs.len() == 1 {
        ty(outputs[0]).to_owned()
    } else {
        format!("[{}; {}]", ty(outputs[0]), outputs.len())
    };
    let signature = format!(
        "pub fn {}({}) -> {result}",
        options.target.name,
        params.join(", ")
    );
    let names = (0..inputs.len())
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>();
    let names = names.iter().map(String::as_str).collect::<Vec<_>>();
    observed(options, numeric, signature, &names, None, policy)
}

fn text(source: &str, span: Span) -> &str {
    &source[span.lo as usize..span.hi as usize]
}

// Reuse the teacher's parsed signature and sealed declarations, never a
// textual search for its name (which could also occur in another item).
pub(super) fn from_teacher(
    root: &super::graph::Node,
    teacher: &QName,
    options: &Options,
    fit: &Fit,
) -> Result<Addition, String> {
    let name = &options.target.name;
    let read = |suffix: &str| {
        let path = format!("src/{}{suffix}", teacher.module);
        let bytes = root
            .snapshot
            .get(&path)
            .ok_or_else(|| format!("missing {path}"))?;
        std::str::from_utf8(bytes).map_err(|e| e.to_string())
    };
    let src = read(".spec.mkt")?;
    let (file, errors) = makoto_syntax::parse_file(FileId(0), FileRole::Spec, src);
    if errors.has_errors() {
        return Err(format!("cannot parse specification of {teacher}"));
    }
    let (item, decl) = file
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Fn(f) if f.name.name == teacher.name && f.generics.is_none() => {
                Some((item, f))
            }
            _ => None,
        })
        .ok_or_else(|| format!("expected a non-generic declaration of {teacher}"))?;
    let renamed = |src: &str, span: Span, ident: Span| {
        format!(
            "{}{}{}",
            &src[span.lo as usize..ident.lo as usize],
            name,
            &src[ident.hi as usize..span.hi as usize]
        )
    };

    let implementation = read(".mkt")?;
    let (body, errors) = makoto_syntax::parse_file(FileId(0), FileRole::Impl, implementation);
    if errors.has_errors() {
        return Err(format!("cannot parse implementation of {teacher}"));
    }
    let function = body
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Fn(f) if f.name.name == teacher.name && f.generics.is_none() => Some(f),
            _ => None,
        })
        .ok_or_else(|| format!("expected a non-generic implementation of {teacher}"))?;
    let end = function
        .ret
        .as_ref()
        .ok_or("expected a return type")?
        .span
        .hi;
    let mut signature = format!(
        "pub fn {name}{}",
        &implementation[function.name.span.hi as usize..end as usize]
    );
    for clause in &function.clauses {
        if matches!(clause.kind, ClauseKind::Uses(_)) {
            write!(signature, " {}", text(implementation, clause.span)).unwrap();
        }
    }

    if let (Task::Approx { max_error: 1.., .. }, Fit::Numeric(numeric)) = (&options.task, fit) {
        if numeric.observations().is_some() {
            let names = function
                .params
                .iter()
                .map(|p| p.name.name.as_str())
                .collect::<Vec<_>>();
            let formula = exact_formula(src, decl, function, numeric);
            return observed(options, numeric, signature, &names, formula, &root.policy);
        }
    }
    let mut spec = renamed(src, item.span, decl.name.span);
    let mut stub = declaration(&signature);
    // Examples can live in either file. Keep them in the same scope so
    // their argument and result expressions resolve exactly as before.
    for (source, items, dst) in [
        (src, &file.items, &mut spec),
        (implementation, &body.items, &mut stub),
    ] {
        let mut first = true;
        for item in items {
            let ItemKind::Example(e) = &item.kind else {
                continue;
            };
            if e.callee.name.name == teacher.name
                && e.callee
                    .prefix
                    .as_ref()
                    .is_none_or(|m| m.name == teacher.module)
            {
                if first {
                    dst.push('\n');
                    first = false;
                }
                write!(dst, "\n{}", renamed(source, item.span, e.callee.name.span)).unwrap();
            }
        }
    }
    Ok(Addition {
        implementation: stub,
        spec,
        contract: "teacher",
    })
}

// This marker lets the front end check the new interface before selecting
// a body. It is never submitted for proof or published.
fn declaration(signature: &str) -> String {
    format!("{signature} {{ unreachable }}")
}

// For a scalar teacher with an explicit formula, the generated error
// postcondition can refer to that same mathematical expression on all inputs.
fn exact_formula<'a>(
    src: &'a str,
    decl: &FnItem,
    function: &FnItem,
    numeric: &Numeric,
) -> Option<&'a str> {
    let bounds = numeric.shape().outputs();
    if bounds.len() != 1
        || bounds[0].max == 1
        || !matches!(
            decl.ret.as_ref()?.kind,
            makoto_syntax::ast::TypeKind::Int(_)
        )
        || !decl
            .params
            .iter()
            .map(|p| &p.name.name)
            .eq(function.params.iter().map(|p| &p.name.name))
    {
        return None;
    }
    let [clause] = decl.clauses.as_slice() else {
        return None;
    };
    let ClauseKind::Ensures(prop) = &clause.kind else {
        return None;
    };
    let ExprKind::Binary {
        op: BinaryOp::Eq,
        lhs,
        rhs,
        ..
    } = &prop.expr.kind
    else {
        return None;
    };
    if !matches!(lhs.kind, ExprKind::Result) {
        return None;
    }
    let formula = text(src, rhs.span);
    // A relation mentioning result on both sides need not define an answer.
    let independent = lex(FileId(0), formula)
        .tokens
        .iter()
        .all(|token| token.kind != TokenKind::Kw(Kw::Result));
    independent.then_some(formula)
}

fn observed(
    options: &Options,
    numeric: &Numeric,
    signature: String,
    names: &[&str],
    formula: Option<&str>,
    policy: &Policy,
) -> Result<Addition, String> {
    let Task::Approx { max_error, .. } = options.task else {
        unreachable!()
    };
    let budget = i64::from(max_error);
    let shape = numeric.shape();
    let (rows, labels) = numeric
        .observations()
        .ok_or("expected fixed numeric observations")?;
    let bounds = shape.outputs();
    let paths = shape.output_paths();
    // Every contract example comes from a distinct observation of that
    // polarity. Honor a package's stricter minima without duplicating rows.
    let positives = policy.positive_examples.max(1) as usize;
    let negatives = policy.negative_examples.max(1) as usize;
    let required = positives.max(negatives);
    if rows.len() < required {
        return Err(format!("generating contract examples for this package requires at least {required} observations"));
    }
    let count = rows.len().min(required.max(4));
    let index = |j: usize| j * (rows.len() - 1) / (count - 1).max(1);
    let mut spec = signature.clone();
    let contract = if let Some(expr) = formula {
        write!(spec, "\n    ensures result <= ({expr}) + {budget}\n    ensures ({expr}) <= result + {budget}").unwrap();
        "bounded-formula"
    } else {
        // Bound the size of the public spec independently of the training
        // set. All observations, including those without clauses, are checked
        // by executing the emitted body against the supplied labels.
        for j in 0..count {
            let i = index(j);
            let guard = shape.conditions(names, &rows[i]).join(" && ");
            for ((path, &value), bound) in paths.iter().zip(&labels[i]).zip(&bounds) {
                let condition = if bound.max == 1 {
                    format!("{path} == {}", value != 0)
                } else if budget == 0 {
                    format!("{path} == {value}")
                } else {
                    let low = (value - budget).max(bound.min);
                    let high = (value + budget).min(bound.max);
                    format!("{low} <= {path} <= {high}")
                };
                write!(spec, "\n    ensures {guard} ==> {condition}").unwrap();
            }
        }
        "observations"
    };

    // Choose a real forbidden outcome. A very large budget might permit
    // the entire output type. In that case also seal one exact prediction.
    let mut examples = String::new();
    for j in 0..required {
        let i = index(j);
        let mut positive = labels[i].clone();
        let mut negative = positive.clone();
        let first = bounds[0];
        let error = if first.max == 1 { 0 } else { budget };
        if positive[0] - error > first.min {
            negative[0] = first.min;
        } else if positive[0] + error < first.max {
            negative[0] = first.max;
        } else if j < negatives {
            positive = numeric.predict(&rows[i], &vec![0; bounds.len()])?;
            negative = positive.clone();
            negative[0] = if positive[0] == first.min {
                first.max
            } else {
                first.min
            };
            let guard = shape.conditions(names, &rows[i]).join(" && ");
            write!(
                spec,
                "\n    ensures {guard} ==> {} == {}",
                paths[0], positive[0]
            )
            .unwrap();
        }
        let (args, good) = shape.literals(&rows[i], &positive);
        let (_, bad) = shape.literals(&rows[i], &negative);
        let call = format!("{}({})", options.target.name, args.join(", "));
        if j < positives {
            write!(examples, "\nexample {call} admits {good};").unwrap();
        }
        if j < negatives {
            write!(examples, "\nexample {call} forbids {bad};").unwrap();
        }
    }
    write!(spec, ";\n{examples}").unwrap();
    Ok(Addition {
        implementation: declaration(&signature),
        spec,
        contract,
    })
}
