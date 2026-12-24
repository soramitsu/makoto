//! Turn fitted models into Makoto source and matching postconditions.
//!
//! The body computes in `BigInt` and clamps to the result type in explicit
//! branches. It uses `BigUint` directly only when no step can subtract. The
//! postcondition spells out the same formula, so the proof covers the
//! arithmetic and every checked conversion for all inputs.
use super::layout::{display, range, type_name, Layout};
use makoto_base::{FileId, Span};
use makoto_core::{QName, Ty};
use makoto_learn::exact::{Cut, Formula, Model};
use makoto_syntax::ast::{ClauseKind, FileRole, FnItem, Item, ItemKind};
use makoto_syntax::lexer::{lex, TokenKind};
use num_bigint::{BigInt, Sign};
use std::collections::BTreeSet;
use std::fmt::Write;

fn parse(source: &str, role: FileRole) -> Result<Vec<Item>, String> {
    let (file, errors) = makoto_syntax::parse_file(FileId(0), role, source);
    if errors.has_errors() {
        return Err("cannot parse the package source".into());
    }
    Ok(file.items)
}

fn text(source: &str, span: Span) -> &str {
    &source[span.lo as usize..span.hi as usize]
}

fn find<'a>(items: &'a [Item], name: &str) -> Option<&'a FnItem> {
    items.iter().find_map(|item| match &item.kind {
        ItemKind::Fn(f) if f.name.name == name && f.generics.is_none() => Some(f),
        _ => None,
    })
}

/// Names a generated helper must not reuse.
pub(super) fn names(sources: &[&str]) -> BTreeSet<String> {
    let mut all = BTreeSet::new();
    for source in sources {
        for token in lex(FileId(0), source).tokens {
            if matches!(token.kind, TokenKind::Ident(_)) {
                all.insert(text(source, token.span).to_owned());
            }
        }
    }
    all
}

/// The callable interface shared by the body and its specification.
#[derive(Default)]
pub(super) struct Signature {
    /// From the opening parenthesis up to the result type.
    pub parameters: String,
    pub result: String,
    pub names: Vec<String>,
}

impl Signature {
    /// One parameter per labeled column.
    pub fn columns(layout: &Layout) -> Self {
        let names: Vec<String> = (0..layout.inputs.len()).map(|i| format!("x{i}")).collect();
        let list: Vec<String> = names
            .iter()
            .zip(&layout.inputs)
            .map(|(name, ty)| format!("{name}: {}", type_name(ty)))
            .collect();
        let output = type_name(&layout.outputs[0]);
        Self {
            parameters: format!("({}) -> ", list.join(", ")),
            result: match layout.outputs.len() {
                1 => output.to_owned(),
                n => format!("[{output}; {n}]"),
            },
            names,
        }
    }

    /// Reuse the parsed declaration in the implementation file.
    pub fn of(source: &str, name: &str) -> Result<Self, String> {
        let items = parse(source, FileRole::Impl)?;
        let f = find(&items, name)
            .ok_or_else(|| format!("expected a non-generic implementation of {name}"))?;
        let ret = f.ret.as_ref().ok_or("expected a result type")?.span;
        Ok(Self {
            parameters: source[f.name.span.hi as usize..ret.lo as usize].to_owned(),
            result: text(source, ret).to_owned(),
            names: f.params.iter().map(|p| p.name.name.clone()).collect(),
        })
    }
}

fn fresh(taken: &mut BTreeSet<String>, base: &str) -> String {
    let mut name = base.to_owned();
    let mut i = 2;
    while !taken.insert(name.clone()) {
        name = format!("{base}{i}");
        i += 1;
    }
    name
}

/// A private function that calls both versions. Its postcondition bounds their
/// difference on every eligible input, using only their two contracts.
pub(super) fn agreement(
    layout: &Layout,
    signature: &Signature,
    taken: &mut BTreeSet<String>,
    [original, learned]: [&str; 2],
    requires: &[String],
    max_error: &BigInt,
) -> (String, String) {
    let name = fresh(taken, &format!("{learned}_agrees"));
    let [a, b] = ["original", "learned"].map(|base| fresh(taken, base));
    let paths = layout.output_paths();
    let conditions: Vec<String> = paths
        .iter()
        .zip(&layout.outputs)
        .map(|(path, ty)| {
            let [x, y] = [&a, &b].map(|v| path.replacen("result", v, 1));
            if *ty == Ty::Bool || is(max_error, 0) {
                return format!("{x} == {y}");
            }
            // Adding the budget must not overflow a machine integer.
            let [x, y] = [x, y].map(|v| match ty {
                Ty::Int(_) => format!("({v} as BigInt)"),
                _ => v,
            });
            format!("{x} <= {y} + {max_error} && {y} <= {x} + {max_error}")
        })
        .collect();
    let mut out = String::new();
    let claim = if is(max_error, 0) {
        format!("`{original}` and `{learned}` return the same result on every eligible input.")
    } else {
        format!(
            "`{original}` and `{learned}` differ by at most {max_error} on every eligible input."
        )
    };
    write!(out, "/// {claim}\nfn {name}{}bool", signature.parameters).unwrap();
    for clause in requires {
        write!(out, "\n    requires {clause}").unwrap();
    }
    let args = signature.names.join(", ");
    write!(
        out,
        "\n    ensures result == true\n{{\n    let {a} = {original}({args});\n    let {b} = {learned}({args});\n    {}\n}}\n",
        conditions.join("\n        && ")
    )
    .unwrap();
    (name, out)
}

/// Clauses of the original function that a learned one can restate.
#[derive(Default)]
pub(super) struct Declared {
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    /// Text after the callee, such as `(5) admits 7;`.
    pub examples: Vec<String>,
}

impl Declared {
    /// A public function states its contract in the specification file, a private one at
    /// its definition.
    pub fn read(spec: &str, implementation: &str, name: &QName) -> Result<Self, String> {
        let mut source = spec;
        let mut items = parse(source, FileRole::Spec)?;
        if find(&items, &name.name).is_none() {
            source = implementation;
            items = parse(source, FileRole::Impl)?;
        }
        let f = find(&items, &name.name)
            .ok_or_else(|| format!("expected a non-generic declaration of {name}"))?;
        let mut all = Self::default();
        for clause in &f.clauses {
            match &clause.kind {
                ClauseKind::Requires(e) => all.requires.push(text(source, e.span()).to_owned()),
                ClauseKind::Ensures(e) => all.ensures.push(text(source, e.span()).to_owned()),
                _ => {}
            }
        }
        for item in &items {
            let ItemKind::Example(e) = &item.kind else {
                continue;
            };
            let own = e
                .callee
                .prefix
                .as_ref()
                .is_none_or(|m| m.name == name.module);
            if own && e.callee.name.name == name.name {
                let rest = &source[e.callee.name.span.hi as usize..item.span.hi as usize];
                all.examples.push(rest.to_owned());
            }
        }
        Ok(all)
    }
}

/// Replace the body of an existing function.
pub(super) fn replace_body(source: &str, name: &str, body: &str) -> Result<String, String> {
    let items = parse(source, FileRole::Impl)?;
    let span = find(&items, name)
        .and_then(|f| f.body.as_ref())
        .ok_or_else(|| format!("expected a non-generic definition of {name}"))?
        .span;
    let mut out = source.to_owned();
    out.replace_range(span.lo as usize..span.hi as usize, body);
    Ok(out)
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Executable `BigInt`.
    Signed,
    /// Executable `BigUint`. Every operand is nonnegative.
    Unsigned,
    /// Mathematical `int`.
    Spec,
}

impl Mode {
    fn suffix(self) -> &'static str {
        match self {
            Self::Signed => "BigInt",
            Self::Unsigned => "BigUint",
            Self::Spec => "",
        }
    }
}

pub(super) struct Emitter<'a> {
    pub layout: &'a Layout,
    pub signature: &'a Signature,
    pub target: &'a str,
    pub taken: BTreeSet<String>,
    pub(super) paths: Vec<String>,
    helpers: String,
    pub helper_names: Vec<String>,
    quotients: Vec<(BigInt, bool, String)>,
}

pub(super) struct Function {
    /// Including the braces.
    pub body: String,
    pub helpers: String,
    pub helper_names: Vec<String>,
    /// One postcondition per output coordinate, without `ensures`.
    pub clauses: Vec<String>,
}

fn negative(n: &BigInt) -> bool {
    n.sign() == Sign::Minus
}

fn is(n: &BigInt, value: i8) -> bool {
    *n == BigInt::from(value)
}

fn constants(model: &Model) -> bool {
    model.leaves().iter().all(|f| f.terms.is_empty())
}

/// Join signed terms. An empty factor stands for the constant one.
fn sum(terms: &[(BigInt, String)], suffix: &str) -> String {
    let mut out = String::new();
    for (c, factor) in terms.iter().filter(|(c, _)| !is(c, 0)) {
        let first = out.is_empty();
        let sign = match (first, negative(c)) {
            (true, false) => "",
            (true, true) => "-",
            (false, false) => " + ",
            (false, true) => " - ",
        };
        out.push_str(sign);
        let size = c.magnitude();
        if factor.is_empty() {
            // A lone literal needs its type from the suffix.
            let suffix = if first { suffix } else { "" };
            write!(out, "{size}{suffix}").unwrap();
        } else if is(c, 1) || is(c, -1) {
            out.push_str(factor);
        } else {
            write!(out, "{size} * {factor}").unwrap();
        }
    }
    if out.is_empty() {
        out = format!("0{suffix}");
    }
    out
}

fn indent(depth: usize) -> String {
    "    ".repeat(depth)
}

impl<'a> Emitter<'a> {
    pub fn new(
        layout: &'a Layout,
        signature: &'a Signature,
        target: &'a str,
        taken: BTreeSet<String>,
    ) -> Self {
        let names: Vec<&str> = signature.names.iter().map(String::as_str).collect();
        Self {
            layout,
            signature,
            target,
            taken,
            paths: layout.input_paths(&names),
            helpers: String::new(),
            helper_names: Vec::new(),
            quotients: Vec::new(),
        }
    }

    fn input(&self, i: usize, mode: Mode) -> String {
        let path = &self.paths[i];
        match (&self.layout.inputs[i], mode) {
            (Ty::Bool, _) => {
                let s = mode.suffix();
                format!("(if {path} {{ 1{s} }} else {{ 0{s} }})")
            }
            (_, Mode::Spec) => format!("({path} as int)"),
            (Ty::BigInt, Mode::Signed) | (Ty::BigUint, Mode::Unsigned) => path.clone(),
            _ => format!("({path} as {})", mode.suffix()),
        }
    }

    fn numerator(&self, f: &Formula, mode: Mode) -> String {
        let mut terms: Vec<(BigInt, String)> = f
            .terms
            .iter()
            .map(|(powers, c)| {
                let factors: Vec<String> = powers
                    .iter()
                    .enumerate()
                    .flat_map(|(i, &e)| std::iter::repeat_n(self.input(i, mode), e.into()))
                    .collect();
                (c.clone(), factors.join(" * "))
            })
            .collect();
        terms.push((f.constant.clone(), String::new()));
        sum(&terms, mode.suffix())
    }

    /// Round toward zero in a private function. The prover handles one
    /// division with an opaque dividend much better than one inside a branch.
    fn quotient(&mut self, divisor: &BigInt, mode: Mode) -> String {
        let unsigned = mode == Mode::Unsigned;
        let known = self
            .quotients
            .iter()
            .find(|(d, u, _)| d == divisor && *u == unsigned);
        if let Some((_, _, name)) = known {
            return name.clone();
        }
        let name = fresh(&mut self.taken, &format!("{}_quotient", self.target));
        let d = divisor;
        if unsigned {
            write!(
                self.helpers,
                "\nfn {name}(n: BigUint) -> BigUint\n    ensures result == (n as int) / {d}\n{{\n    n / {d}\n}}\n"
            )
        } else {
            write!(
                self.helpers,
                "\nfn {name}(n: BigInt) -> BigInt\n    ensures result == (if (n as int) >= 0 {{ (n as int) / {d} }} else {{ -((-(n as int)) / {d}) }})\n{{\n    if n >= 0 {{ ((n as BigUint) / {d}) as BigInt }} else {{ -((((-n) as BigUint) / {d}) as BigInt) }}\n}}\n"
            )
        }
        .unwrap();
        self.helper_names.push(name.clone());
        self.quotients
            .push((divisor.clone(), unsigned, name.clone()));
        name
    }

    fn formula(&mut self, f: &Formula, mode: Mode, unsigned: bool) -> String {
        let n = self.numerator(f, mode);
        if is(&f.divisor, 1) {
            return n;
        }
        let d = &f.divisor;
        match mode {
            Mode::Spec if unsigned => format!("({n}) / {d}"),
            Mode::Spec => format!("(if {n} >= 0 {{ ({n}) / {d} }} else {{ -((-({n})) / {d}) }})"),
            _ => format!("{}({n})", self.quotient(d, mode)),
        }
    }

    /// The condition of a cut and whether it selects the branch above.
    fn condition(&self, cut: &Cut, mode: Mode) -> (String, bool) {
        let mut weights = cut.weights.iter().enumerate().filter(|(_, w)| !is(w, 0));
        if let (Some((i, w)), None) = (weights.next(), weights.next()) {
            if self.layout.inputs[i] == Ty::Bool && is(w, 1) && is(&cut.limit, 1) {
                return (self.paths[i].clone(), true);
            }
        }
        let terms: Vec<(BigInt, String)> = cut
            .weights
            .iter()
            .enumerate()
            .map(|(i, w)| (w.clone(), self.input(i, mode)))
            .collect();
        (format!("{} < {}", sum(&terms, ""), cut.limit), false)
    }

    /// Nested conditionals. `leaf` renders one formula.
    fn tree(
        &mut self,
        model: &Model,
        mode: Mode,
        depth: usize,
        leaf: &mut dyn FnMut(&mut Self, &Formula) -> String,
    ) -> String {
        match model {
            Model::Leaf(f) => leaf(self, f),
            Model::Split { cut, below, above } => {
                let (condition, swap) = self.condition(cut, mode);
                let below = self.tree(below, mode, depth + 1, leaf);
                let above = self.tree(above, mode, depth + 1, leaf);
                let (yes, no) = if swap { (above, below) } else { (below, above) };
                let (inner, outer) = (indent(depth + 1), indent(depth));
                format!(
                    "if {condition} {{\n{inner}{yes}\n{outer}}} else {{\n{inner}{no}\n{outer}}}"
                )
            }
        }
    }

    fn expression(&mut self, model: &Model, mode: Mode, unsigned: bool, depth: usize) -> String {
        self.tree(model, mode, depth, &mut |e, f| e.formula(f, mode, unsigned))
    }

    /// Whether all intermediate values are natural numbers by construction.
    fn unsigned(&self, model: &Model, output: &Ty) -> bool {
        fn natural(m: &Model) -> bool {
            match m {
                Model::Leaf(f) => {
                    !negative(&f.constant) && f.terms.iter().all(|(_, c)| !negative(c))
                }
                Model::Split { cut, below, above } => {
                    !negative(&cut.limit)
                        && !cut.weights.iter().any(negative)
                        && natural(below)
                        && natural(above)
                }
            }
        }
        let zero = BigInt::default();
        *output == Ty::BigUint
            && natural(model)
            && self
                .layout
                .inputs
                .iter()
                .all(|t| range(t).min.is_some_and(|low| low >= zero))
    }

    /// Statements ending in a value of the output type, and its specification.
    fn output(&mut self, model: &Model, ty: &Ty) -> (String, String) {
        let bounds = range(ty);
        let split = matches!(model, Model::Split { .. });
        let group = |s: String| if split { format!("({s})") } else { s };
        if constants(model) {
            let ty = ty.clone();
            let leaf = |suffix: bool| {
                let (ty, bounds) = (ty.clone(), bounds.clone());
                move |_: &mut Self, f: &Formula| {
                    let n = bounds.clamp(f.predict(&[]));
                    let suffix = if suffix && ty != Ty::Bool {
                        type_name(&ty)
                    } else {
                        ""
                    };
                    format!("{}{suffix}", display(&ty, &n))
                }
            };
            let body = self.tree(model, Mode::Signed, 1, &mut leaf(true));
            let spec = self.tree(model, Mode::Spec, 2, &mut leaf(false));
            return (body, group(spec));
        }
        if self.unsigned(model, ty) {
            let body = self.expression(model, Mode::Unsigned, true, 1);
            let spec = self.expression(model, Mode::Spec, true, 2);
            return (body, group(spec));
        }
        let body = self.expression(model, Mode::Signed, false, 1);
        let spec = self.expression(model, Mode::Spec, false, 3);
        if *ty == Ty::Bool {
            return (
                if split {
                    let value = self.value();
                    format!("let {value} = {body};\n    {value} >= 1")
                } else {
                    format!("{body} >= 1")
                },
                format!("(({spec}) >= 1)"),
            );
        }
        let Some(min) = bounds.min else {
            return (body, group(spec));
        };
        let value = self.value();
        let name = type_name(ty);
        let mut code = format!(
            "let {value} = {body};\n    if {value} < {min} {{\n        {min}{name}\n    }} else "
        );
        let mut clause = format!("(if ({spec}) < {min} {{\n            {min}\n        }} else ");
        if let Some(max) = bounds.max {
            write!(
                code,
                "if {value} > {max} {{\n        {max}{name}\n    }} else "
            )
            .unwrap();
            // The specification has no `else if`.
            write!(
                clause,
                "{{ if ({spec}) > {max} {{\n            {max}\n        }} else {{\n            {spec}\n        }} }})"
            )
            .unwrap();
        } else {
            write!(clause, "{{\n            {spec}\n        }})").unwrap();
        }
        write!(code, "{{\n        {value} as {name}\n    }}").unwrap();
        (code, clause)
    }

    /// A local name that no parameter uses.
    fn value(&self) -> String {
        let mut name = String::from("value");
        while self.signature.names.contains(&name) {
            name.push('_');
        }
        name
    }

    pub fn function(mut self, models: &[&Model]) -> Function {
        let paths = self.layout.output_paths();
        let outputs = self.layout.outputs.clone();
        let mut clauses = Vec::new();
        let mut leaves = Vec::new();
        let single = outputs.len() == 1;
        for (k, (model, ty)) in models.iter().zip(&outputs).enumerate() {
            let (body, spec) = self.output(model, ty);
            clauses.push(format!("{} == {spec}", paths[k]));
            // Keep the branches of different outputs apart, so that their
            // combinations do not multiply in the caller.
            if single || !body.contains('{') {
                leaves.push(body);
                continue;
            }
            let name = fresh(&mut self.taken, &format!("{}_output{k}", self.target));
            write!(
                self.helpers,
                "\nfn {name}{}{}\n    ensures result == {spec}\n{{\n    {body}\n}}\n",
                self.signature.parameters,
                type_name(ty)
            )
            .unwrap();
            leaves.push(format!("{name}({})", self.signature.names.join(", ")));
            self.helper_names.push(name);
        }
        let result = if single && self.layout.output_paths() == ["result"] {
            leaves.remove(0)
        } else if single {
            // One coordinate inside a record or array. Name it first, since
            // the statements above do not fit into a field.
            let value = format!("{}_", self.value());
            let inner = self.layout.result(&[value.clone()]);
            format!(
                "let {value} = {{\n    {}\n    }};\n    {inner}",
                leaves.remove(0)
            )
        } else {
            self.layout.result(&leaves)
        };
        Function {
            body: format!("{{\n    {result}\n}}"),
            helpers: self.helpers,
            helper_names: self.helper_names,
            clauses,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sums_keep_signs_and_type_lone_literals() {
        let t = |c: i32, f: &str| (BigInt::from(c), f.to_owned());
        assert_eq!(sum(&[t(3, "x"), t(-5, "")], "BigInt"), "3 * x - 5");
        assert_eq!(sum(&[t(-1, "x"), t(1, "y"), t(0, "z")], ""), "-x + y");
        assert_eq!(sum(&[t(-7, "")], "BigInt"), "-7BigInt");
        assert_eq!(sum(&[], "BigUint"), "0BigUint");
    }

    #[test]
    fn declarations_keep_their_own_clauses_and_examples() {
        let name = QName::new("m", "f");
        let d = Declared::read(
            "pub fn f(x: BigInt) -> BigInt requires x > 0 ensures result == 2 * x ensures x < result;\nexample f(1) admits 2;\nexample g(1) admits 3;",
            "",
            &name,
        )
        .unwrap();
        assert_eq!(d.requires, ["x > 0"]);
        assert_eq!(d.ensures, ["result == 2 * x", "x < result"]);
        assert_eq!(d.examples, ["(1) admits 2;"]);
        assert!(Declared::read("pub fn g(x: BigInt) -> BigInt;", "", &name).is_err());
    }
}
