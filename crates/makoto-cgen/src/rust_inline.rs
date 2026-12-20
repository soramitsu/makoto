//! Inlinable release definitions from the same verified Core as the C library.
//! Unsupported definitions have no entry. Consumers retain the C exports.
use super::{bit_width, checked_add, lexicographic, public_functions, public_symbol, Code};
use crate::Mode;
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};

#[path = "saturating.rs"]
mod saturating;
#[path = "scalar_order.rs"]
mod scalar_order;
#[path = "zero_product.rs"]
mod zero_product;

pub(crate) fn definitions(
    program: &Program,
    mode: Mode,
    modules: &BTreeSet<String>,
) -> BTreeMap<String, String> {
    if mode != Mode::Release {
        return BTreeMap::new();
    }
    public_functions(program, modules)
        .filter_map(|(_, f)| {
            let name = public_symbol(&program.package, &f.name);
            let source = definition(program, f, &name)?;
            Some((name, source))
        })
        .collect()
}
fn scalar(ty: &Ty) -> Option<&'static str> {
    match ty {
        Ty::Int(t) => Some(t.name()),
        Ty::Bool => Some("bool"),
        _ => None,
    }
}
fn byte_slice(ty: &Ty) -> bool {
    matches!(ty, Ty::Slice(t) if **t == Ty::Int(IntTy::U8))
}

fn local_type(ty: &Ty) -> Option<String> {
    match ty {
        Ty::Array(elem, n) => Some(format!("[{}; {n}]", scalar(elem)?)),
        _ => Some(scalar(ty)?.into()),
    }
}

fn definition(program: &Program, f: &Func, name: &str) -> Option<String> {
    // Only the exported entry must accept arbitrary inputs. The source
    // checker has already established preconditions at internal calls.
    if !f.requires.is_empty() || !name.bytes().all(|b| b == b'_' || b.is_ascii_alphanumeric()) {
        return None;
    }
    let mut code = Code::default();
    code.line("// Generated from Makoto Core with --release --library-json --inline-rust.");
    code.line("const _: () = assert!(usize::BITS == 64);");
    // Expose the native ordering as well as the unsigned rank. Converting
    // to a rank and back can otherwise leave two comparisons in a caller.
    if let Some([a, b]) = lexicographic::recognize(f, f.body.as_deref()?) {
        code.line("#[inline(always)]");
        code.begin(&format!(
            "pub fn ordering_{name}(v0: &[u8], v1: &[u8]) -> ::core::cmp::Ordering"
        ));
        code.line(format!("v{}.cmp(v{})", a.0, b.0));
        code.end();
        code.line("#[inline(always)]");
        code.begin(&format!("pub fn {name}(v0: &[u8], v1: &[u8]) -> u8"));
        code.line(format!("(ordering_{name}(v0, v1) as i8 + 1) as u8"));
        code.end();
        return Some(code.text);
    }
    let mut pending = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut entry = Code {
        depth: 1,
        ..Code::default()
    };
    function(
        program,
        f,
        &format!("pub fn {name}"),
        &mut code,
        &mut entry,
        &mut pending,
    )?;
    // Each exported definition is self-contained. Emit a shared callee
    // only once inside its entry, even when several helpers depend on it.
    while let Some(id) = pending.pop_first() {
        if !seen.insert(id) {
            continue;
        }
        let mut body = Code {
            depth: 2,
            ..Code::default()
        };
        function(
            program,
            &program.fns[id],
            &format!("fn helper{id}"),
            &mut code,
            &mut body,
            &mut pending,
        )?;
        code.text.push_str(&body.text);
        code.end();
    }
    code.text.push_str(&entry.text);
    code.end();
    Some(code.text)
}

fn function(
    program: &Program,
    f: &Func,
    signature: &str,
    code: &mut Code,
    output: &mut Code,
    pending: &mut BTreeSet<usize>,
) -> Option<()> {
    if !f.effects.is_empty() || f.partial || f.trait_contract.is_some() || !f.decreases.is_empty() {
        return None;
    }
    let body = f.body.as_deref()?;
    let mut parameters = Vec::new();
    for p in &f.params {
        let ty = &f.locals[p.local.index()].ty;
        let spelling = match p.mode {
            ParamMode::Ref if byte_slice(ty) => "&[u8]".to_string(),
            ParamMode::RefMut => format!("&mut {}", scalar(ty)?),
            ParamMode::Value => scalar(ty)?.to_owned(),
            _ => return None,
        };
        parameters.push(format!("v{}: {spelling}", p.local.0));
    }
    code.line("#[inline(always)]");
    code.line("#[allow(unused_mut, unused_variables, unused_assignments)]");
    code.line("#[allow(clippy::needless_return, clippy::too_many_arguments)]");
    code.begin(&format!(
        "{signature}({}) -> {}",
        parameters.join(", "),
        scalar(&f.ret)?
    ));
    if checked_add::recognize(f, body).is_some() {
        checked_add::emit_rust(output);
    } else if let Some(scale) = super::checked_scale::recognize(f, body) {
        scale.emit_rust(output);
    } else if bit_width::recognize(f, body) {
        output.line(format!(
            "({}::BITS - v0.leading_zeros()) as {}",
            scalar(&f.ret)?,
            scalar(&f.ret)?
        ));
    } else if let Some(order) = scalar_order::recognize(f, body) {
        order.emit(output);
    } else if let Some(method) = saturating::recognize(f, body) {
        output.line(format!("v0.{method}(v1)"));
    } else if let Some([a, b]) = lexicographic::recognize(f, body) {
        // Rust slice order has the same semantics. Ordering has signed discriminants -1, 0 and 1.
        output.line(format!("(v{}.cmp(v{}) as i8 + 1) as u8", a.0, b.0));
    } else {
        for (i, local) in f.locals.iter().enumerate().skip(f.params.len()) {
            output.line(format!("let mut v{i}: {};", local_type(&local.ty)?));
        }
        let mut emitter = Body(f, pending);
        if let Some((prefix, minimum)) = scalar_order::minimum(f, body) {
            emitter.block(output, prefix)?;
            minimum.emit(output);
        } else {
            emitter.block(output, zero_product::without_guard(program, f, body))?;
        }
    }
    Some(())
}
struct Body<'a>(&'a Func, &'a mut BTreeSet<usize>);
impl Body<'_> {
    fn local(&self, id: LocalId) -> String {
        if self
            .0
            .params
            .get(id.index())
            .is_some_and(|p| p.mode == ParamMode::RefMut)
        {
            format!("*v{}", id.0)
        } else {
            format!("v{}", id.0)
        }
    }
    fn operand(&self, op: &Operand) -> Option<String> {
        match op {
            Operand::Copy(id) => Some(self.local(*id)),
            Operand::Const(ConstVal::Bool(v)) => Some(v.to_string()),
            Operand::Const(ConstVal::Int { value, ty }) => Some(format!("{value}{}", ty.name())),
            _ => None,
        }
    }
    fn slice(&self, p: &Place) -> Option<String> {
        (p.proj.is_empty() && byte_slice(&self.0.locals[p.local.index()].ty))
            .then(|| self.local(p.local))
    }
    fn sequence(&self, p: &Place) -> Option<String> {
        if p.proj.is_empty() && matches!(self.0.locals[p.local.index()].ty, Ty::Array(..)) {
            Some(self.local(p.local))
        } else {
            self.slice(p)
        }
    }

    fn expr(&self, rv: &Rvalue) -> Option<String> {
        use BinOp::*;
        match rv {
            Rvalue::Use(op) => self.operand(op),
            Rvalue::Len(p) => Some(format!("{}.len()", self.sequence(p)?)),
            Rvalue::Array(items) => {
                let values: Vec<_> = items
                    .iter()
                    .map(|x| self.operand(x))
                    .collect::<Option<_>>()?;
                Some(format!("[{}]", values.join(", ")))
            }
            Rvalue::Load(p) => match p.proj.as_slice() {
                [] => Some(self.local(p.local)),
                [Proj::Index(i)] => Some(format!("v{}[v{}]", p.local.0, i.0)),
                _ => None,
            },
            Rvalue::Cast { arg, to, .. } => {
                Some(format!("{} as {}", self.operand(arg)?, to.name()))
            }
            Rvalue::Unary { op, arg } => {
                let x = self.operand(arg)?;
                Some(match op {
                    UnOp::Neg => format!("({x}).wrapping_neg()"),
                    UnOp::BitNot | UnOp::Not => format!("!{x}"),
                })
            }
            Rvalue::Binary { op, lhs, rhs } => {
                let (x, y) = (self.operand(lhs)?, self.operand(rhs)?);
                // After replay the checked operations cannot overflow.
                let symbol = match op {
                    Add | AddWrap => return Some(format!("({x}).wrapping_add({y})")),
                    Sub | SubWrap => return Some(format!("({x}).wrapping_sub({y})")),
                    Mul | MulWrap => return Some(format!("({x}).wrapping_mul({y})")),
                    Div => "/",
                    Rem => "%",
                    Eq => "==",
                    Ne => "!=",
                    Lt => "<",
                    Gt => ">",
                    Le => "<=",
                    Ge => ">=",
                    BitAnd => "&",
                    BitOr => "|",
                    BitXor => "^",
                    Shl | ShlWrap => "<<",
                    Shr => ">>",
                };
                Some(format!("{x} {symbol} {y}"))
            }
            _ => None,
        }
    }
    fn block(&mut self, out: &mut Code, block: &[Stmt]) -> Option<()> {
        use StmtKind::*;
        for stmt in block {
            match &stmt.kind {
                Let { dst, rv } => out.line(format!("v{} = {};", dst.0, self.expr(rv)?)),
                Assign { place, src } if place.proj.is_empty() => out.line(format!(
                    "{} = {};",
                    self.local(place.local),
                    self.operand(src)?
                )),
                BoundsCheck { dst, index, place } => {
                    self.sequence(place)?;
                    // Rust checks the subscript on every actual access.
                    // Save the index here in case its source changes.
                    out.line(format!("v{} = {};", dst.0, self.operand(index)?));
                }
                Call {
                    dst: Some(dst),
                    callee: Callee::Fn(id),
                    args,
                    ..
                } => {
                    self.1.insert(id.index());
                    let mut actual = Vec::new();
                    for (i, arg) in args.iter().enumerate() {
                        actual.push(match arg {
                            // Evaluate values before taking any loans, as Core does.
                            Arg::Value(op) => {
                                out.line(format!("let arg{i} = {};", self.operand(op)?));
                                format!("arg{i}")
                            }
                            Arg::Shared(place) => self.slice(place)?,
                            Arg::Mut(p) if p.proj.is_empty() => {
                                format!("&mut {}", self.local(p.local))
                            }
                            _ => return None,
                        });
                    }
                    out.line(format!(
                        "v{} = helper{}({});",
                        dst.0,
                        id.0,
                        actual.join(", ")
                    ));
                }
                If {
                    cond,
                    then_block,
                    else_block,
                } => {
                    out.begin(&format!("if {}", self.operand(cond)?));
                    self.block(out, then_block)?;
                    out.end();
                    if !else_block.is_empty() {
                        out.begin("else");
                        self.block(out, else_block)?;
                        out.end();
                    }
                }
                While {
                    head, cond, body, ..
                } => {
                    out.begin("loop");
                    self.block(out, head)?;
                    out.line(format!("if !{} {{ break; }}", self.operand(cond)?));
                    self.block(out, body)?;
                    out.end();
                }
                Return { value: Some(op) } => out.line(format!("return {};", self.operand(op)?)),
                _ => return None,
            }
        }
        Some(())
    }
}
