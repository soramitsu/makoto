//! Inlinable release definitions from the same verified Core as the C library.
//! Unsupported definitions have no entry. Consumers retain the C exports.
use super::{bit_width, checked_add, lexicographic, public_functions, public_symbol, stream_prefix, Code};
use crate::Mode;
use makoto_core::*;
use std::collections::{BTreeMap, BTreeSet};

#[path = "bounded_ceil.rs"]
mod bounded_ceil;
#[path = "bounded_counter.rs"]
mod bounded_counter;
#[path = "bounded_product.rs"]
mod bounded_product;
#[path = "byte_match.rs"]
mod byte_match;
#[path = "checked_decrement.rs"]
mod checked_decrement;
#[path = "guarded_predicate.rs"]
mod guarded_predicate;
#[path = "predicate.rs"]
mod predicate;
#[path = "saturating.rs"]
mod saturating;
#[path = "scalar_order.rs"]
mod scalar_order;
#[path = "scalar_select.rs"]
mod scalar_select;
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
    // An inlined body has no return at which to clear the registers (D-212). The form for
    // slices below does not reach the same test in `function`.
    if f.clear_registers {
        return None;
    }
    let mut code = Code::default();
    code.line("// Generated from Makoto Core with --release --library-json --inline-rust.");
    code.line("const _: () = assert!(usize::BITS == 64);");
    if let Some(word) = bounded_counter::recognize(f, f.body.as_deref()?) {
        bounded_counter::emit(&mut code, name, word);
    }
    if let Some((word, limit)) = bounded_counter::slot(f, f.body.as_deref()?) {
        bounded_counter::emit_slot(&mut code, name, word, limit);
    } else if let Some(word) = bounded_counter::successor(f, f.body.as_deref()?) {
        bounded_counter::emit_successor(&mut code, name, word);
    }
    if let Some(order) = scalar_order::recognize(f, f.body.as_deref()?) {
        order.emit_ordering(&mut code, name);
    }
    // A one-word key can omit both tie-breaks. Only offer the native
    // comparison when we know the complete two-word ordering.
    if let Some(order) = scalar_order::pair(program, f, f.body.as_deref()?) {
        order.emit_optional_tail(&mut code, name);
        order.emit_lazy_tail(&mut code, name);
    }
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
    if lexicographic::common_prefix(f, f.body.as_deref()?).is_some() {
        // A caller narrowing a shared prefix often keeps its entire bound.
        // Keep that walk small and locate a difference only when it shrinks.
        code.line("#[inline(always)]");
        code.begin(&format!(
            "pub fn bounded_{name}(v0: &[u8], v1: &[u8], limit: usize) -> usize"
        ));
        code.line("let n = limit.min(v0.len()).min(v1.len());");
        code.line("let (a, b) = (&v0[..n], &v1[..n]);");
        code.line("if a == b { return n; }");
        code.line("#[inline(never)]");
        code.begin("fn mismatch(a: &[u8], b: &[u8]) -> usize");
        code.line(format!("{name}(a, b)"));
        code.end();
        code.line("mismatch(a, b)");
        code.end();
    }
    Some(code.text)
}

// The first 16 bytes already match. Keep the word loop out of the
// calling code when the entire suffix matches too.
fn long_prefix_suffix(output: &mut Code) {
    output.begin("if n > 48");
    output.line("if a[16..] == b[16..] { return n; }");
    output.line("#[inline(never)]");
    output.begin("fn mismatch(a: &[u8], b: &[u8]) -> usize");
    output.line("let (a, x) = a.as_chunks::<8>();");
    output.line("let (b, y) = b.as_chunks::<8>();");
    output.begin("for (i, (&l, &r)) in a.iter().zip(b).enumerate()");
    // Put the first byte in the least significant bits on every target.
    output.line("let diff = u64::from_le_bytes(l) ^ u64::from_le_bytes(r);");
    output.line("if diff != 0 { return i * 8 + diff.trailing_zeros() as usize / 8; }");
    output.end();
    output.line("a.len() * 8 + x.iter().zip(y).take_while(|(l, r)| l == r).count()");
    output.end();
    output.line("return 16 + mismatch(&a[16..], &b[16..]);");
    output.end();
}

fn function(
    program: &Program,
    f: &Func,
    signature: &str,
    code: &mut Code,
    output: &mut Code,
    pending: &mut BTreeSet<usize>,
) -> Option<()> {
    // Without a definition here, a caller has none either and stays behind its C export.
    if !f.effects.is_empty()
        || f.partial
        || f.clear_registers
        || f.trait_contract.is_some()
        || !f.decreases.is_empty()
    {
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
    let selection = scalar_select::recognize(f, body);
    // Rust callers can branch directly on the comparison. Keep the byte
    // export for callers that consume the numeric tag.
    if let Some(name) = signature.strip_prefix("pub fn ") {
        if let Some(choice) = &selection {
            choice.emit_flags(code, name);
        }
        if let Some(keys) = scalar_order::flagged(f, body) {
            keys.emit(code, name);
        }
        if let Some(decrement) = checked_decrement::recognize(f, body) {
            decrement.emit(code, name);
        }
        if let Some(test) = predicate::comparison(f, body) {
            let expr = Body(f, pending, program).expr(test)?;
            code.line("#[inline(always)]");
            code.line("#[allow(dead_code, unused_variables)]");
            code.begin(&format!(
                "pub fn predicate_{name}({}) -> bool",
                parameters.join(", ")
            ));
            code.line(expr);
            code.end();
            if let Some(method) = predicate::order_test(f, test) {
                code.line("#[inline(always)]");
                code.line("#[allow(dead_code)]");
                code.begin(&format!(
                    "pub fn order_{name}(order: ::core::cmp::Ordering) -> bool"
                ));
                code.line(format!("order.{method}()"));
                code.end();
            }
        } else if let Some(test) = guarded_predicate::recognize(f, body) {
            test.emit(name, code);
        } else if let Some(word) = predicate::optional(f, body) {
            let t = word.name();
            code.line("#[inline(always)]");
            code.line("#[allow(dead_code)]");
            code.begin(&format!(
                "pub fn optional_{name}(index: Option<{t}>, fallback: Option<{t}>) -> Option<{t}>"
            ));
            code.line("index.or(fallback)");
            code.end();
        } else if let Some(rhs) = saturating::addend(program, f, body) {
            // Preserve the carry as absence for callers accumulating an
            // exact sum. A sum of MAX itself is still a successful result.
            code.line("#[inline(always)]");
            code.line("#[allow(dead_code)]");
            code.begin(&format!(
                "pub fn checked_{name}({}) -> Option<{}>",
                parameters.join(", "),
                scalar(&f.ret)?
            ));
            code.line(format!("v0.checked_add({rhs})"));
            code.end();
            code.line("#[inline(always)]");
            code.line("#[allow(dead_code)]");
            code.begin(&format!(
                "pub fn overflowing_{name}({}) -> ({}, bool)",
                parameters.join(", "),
                scalar(&f.ret)?
            ));
            code.line(format!("v0.overflowing_add({rhs})"));
            code.end();
        }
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
    } else if let Some(table) = byte_match::recognize(f, body) {
        table.emit(output);
    } else if let Some(order) = scalar_order::recognize(f, body) {
        order.emit(output);
    } else if let Some(order) = scalar_order::pair(program, f, body) {
        order.emit_pair(output);
    } else if let Some(table) = bounded_ceil::recognize(f, body) {
        table.emit(output);
    } else if let Some(d) = bounded_ceil::strict_bound(program, f, body) {
        output.line(format!("u8::from(v0.saturating_mul({d}) < v1)"));
    } else if let Some(bound) = bounded_product::recognize(program, f, body) {
        bounded_product::emit(output, bound);
    } else if let Some(method) = saturating::recognize(f, body) {
        output.line(format!("v0.{method}(v1)"));
    } else if let Some(choice) = selection {
        choice.emit(output);
    } else if let Some([a, b]) = lexicographic::recognize(f, body) {
        // Rust slice order has the same semantics. Ordering has signed discriminants -1, 0 and 1.
        output.line(format!("(v{}.cmp(v{}) as i8 + 1) as u8", a.0, b.0));
    } else if let Some([a, b]) = lexicographic::common_prefix(f, body) {
        // Check complete words in order. A final overlapping load cannot
        // mask an earlier difference because its overlap already matched.
        output.line(format!("let n = v{}.len().min(v{}.len());", a.0, b.0));
        output.line(format!("let (a, b) = (&v{}[..n], &v{}[..n]);", a.0, b.0));
        output.line("if n == 0 { return 0; }");
        // Exactly 16 bytes still fit in two eight-byte loads.
        for (width, ty, lower) in [
            (16, "u128", 17),
            (8, "u64", 8),
            (4, "u32", 4),
            (2, "u16", 2),
        ] {
            output.begin(&format!("if n >= {lower}"));
            let difference = |chunk: &str| {
                format!(
                    "let diff = {ty}::from_le_bytes(*a.{chunk}_chunk().unwrap()) ^ {ty}::from_le_bytes(*b.{chunk}_chunk().unwrap());"
                )
            };
            output.line(difference("first"));
            output.line("if diff != 0 { return diff.trailing_zeros() as usize / 8; }");
            if width == 16 {
                long_prefix_suffix(output);
                // At 33..=48 bytes the first and last words leave a gap.
                // The middle word covers it without a slice comparison.
                output.begin("if n > 32");
                output.line("let diff = u128::from_le_bytes(*a[16..].first_chunk().unwrap()) ^ u128::from_le_bytes(*b[16..].first_chunk().unwrap());");
                output.line("if diff != 0 { return 16 + diff.trailing_zeros() as usize / 8; }");
                output.end();
            }
            output.line(difference("last"));
            // A zero difference has exactly one word of trailing zeros.
            // For two native registers, avoid a wide count on equality.
            if width == 16 {
                output.line("if diff == 0 { return n; }");
            }
            output.line(format!(
                "return n - {width} + diff.trailing_zeros() as usize / 8;"
            ));
            output.end();
        }
        output.line("usize::from(a[0] == b[0])");
    } else {
        for (i, local) in f.locals.iter().enumerate().skip(f.params.len()) {
            output.line(format!("let mut v{i}: {};", local_type(&local.ty)?));
        }
        let mut emitter = Body(f, pending, program);
        if let Some((prefix, minimum)) = scalar_order::minimum(f, body) {
            emitter.block(output, prefix)?;
            minimum.emit(output);
        } else {
            emitter.block(output, zero_product::without_guard(program, f, body))?;
        }
    }
    Some(())
}
/// A dereference binds less tightly than a method call on it.
fn receiver(value: String) -> String {
    if value.starts_with('*') { format!("({value})") } else { value }
}
struct Body<'a>(&'a Func, &'a mut BTreeSet<usize>, &'a Program);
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
    fn sum(&self, sum: &stream_prefix::Sum) -> Option<String> {
        use stream_prefix::Term;
        let mut text: Option<String> = None;
        for (term, k) in &sum.terms {
            let value = match term {
                Term::Local(id) => match self.0.locals[id.index()].ty {
                    Ty::Int(IntTy::Usize) => self.local(*id),
                    _ => format!("({} as usize)", self.local(*id)),
                },
                Term::Length(p) => format!("{}.len()", self.sequence(p)?),
                Term::Field(_) | Term::Middle(_) => return None,
            };
            text = Some(match (*k, text) {
                (1, None) => value,
                (1, Some(sum)) => format!("{}.wrapping_add({value})", receiver(sum)),
                (u64::MAX, Some(sum)) => format!("{}.wrapping_sub({value})", receiver(sum)),
                (k, None) => format!("{}.wrapping_mul({k})", receiver(value)),
                (k, Some(sum)) => format!(
                    "{}.wrapping_add({}.wrapping_mul({k}))",
                    receiver(sum),
                    receiver(value)
                ),
            });
        }
        Some(match (sum.constant, text) {
            (n, None) => format!("{n}usize"),
            (0, Some(sum)) => sum,
            (n, Some(sum)) => format!("{}.wrapping_add({n})", receiver(sum)),
        })
    }

    /// Advance the cursors over equal bytes, or return at the first difference.
    /// A stream that would leave its slice skips nothing and panics where it did before.
    fn skip_common_prefix(&self, out: &mut Code, plan: &stream_prefix::Plan) -> Option<()> {
        use stream_prefix::Exit;
        out.open();
        for (i, limit) in plan.limits.iter().enumerate() {
            let (low, high) = (self.sum(&limit.low)?, self.sum(&limit.high)?);
            let distance = if limit.ordered { "saturating_sub" } else { "wrapping_sub" };
            let least = if i == 0 { String::new() } else { ".min(shared)".into() };
            out.line(format!("let shared = {}.{distance}({low}){least};", receiver(high)));
        }
        let mut guards = Vec::new();
        let mut ranges = Vec::new();
        for stream in &plan.streams {
            let (start, bytes) = (self.sum(&stream.index)?, self.sequence(&stream.place)?);
            ranges.push(format!("{bytes}.get({start}..).and_then(|s| s.get(..shared))"));
        }
        for (i, (read, step)) in plan.reads.iter().enumerate() {
            if plan.within(read) {
                continue;
            }
            let (start, len) = (self.sum(&read.index)?, self.sequence(&read.place)?);
            if *step == 0 {
                guards.push(format!("{start} < {len}.len()"));
            } else {
                out.line(format!("let read{i} = {start};"));
                guards.push(format!("read{i} <= {len}.len() && shared <= {len}.len() - read{i}"));
            }
        }
        // `ranges` has a value if both streams hold `shared` bytes and each other subscript
        // of those iterations is in its slice. No limit ends the loop within them. A
        // difference returns what the loop would return at it. Without one, the loop goes on
        // after the ranges. If there is no value, none of this runs, and all results and
        // panics are those of the loop.
        let both = format!("{}.zip({})", ranges[0], ranges[1]);
        out.line(if guards.is_empty() {
            format!("let ranges = {both};")
        } else {
            format!("let ranges = if {} {{ {both} }} else {{ None }};", guards.join(" && "))
        });
        out.begin("if let Some((a, b)) = ranges");
        let mut skipped = "shared";
        match &plan.exit {
            Exit::Constants([less, greater]) => {
                let less = self.operand(&Operand::Const(less.clone()))?;
                let greater = self.operand(&Operand::Const(greater.clone()))?;
                out.lines(include_str!("stream_first.rs.txt"));
                out.line("let (x, y, a, b) = first(a, b);");
                if less == greater {
                    out.line(format!("if x != y || (!a.is_empty() && a != b) {{ return {less}; }}"));
                } else {
                    out.line(format!("if x != y {{ return if x < y {{ {less} }} else {{ {greater} }}; }}"));
                    out.begin("if !a.is_empty()");
                    out.line("let order = a.cmp(b);");
                    out.line(format!("if order.is_ne() {{ return if order.is_lt() {{ {less} }} else {{ {greater} }}; }}"));
                    out.end();
                }
            }
            Exit::Position(_) | Exit::Resume => {
                skipped = "skipped";
                out.lines(include_str!("stream_shared.rs.txt"));
                out.line("let skipped = shared_prefix(a, b);");
            }
        }
        for (cursor, step) in &plan.cursors {
            let method = if *step == 1 { "wrapping_add" } else { "wrapping_sub" };
            let cast = match self.0.locals[cursor.index()].ty {
                Ty::Int(IntTy::Usize) => "",
                _ => " as u64",
            };
            let cursor = self.local(*cursor);
            out.line(format!("{cursor} = {cursor}.{method}({skipped}{cast});"));
        }
        if let Exit::Position(sum) = &plan.exit {
            out.line(format!("if skipped < shared {{ return {}; }}", self.sum(sum)?));
        }
        out.end();
        out.end();
        Some(())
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
                    if let Some(plan) = stream_prefix::analyze(self.2, self.0, head, cond, body) {
                        self.skip_common_prefix(out, &plan)?;
                    }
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
