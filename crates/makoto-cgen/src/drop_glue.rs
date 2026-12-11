//! [0.2] Drop glue (`kotowari/05-toolchain.md` §11.6): one `static` function per affine
//! type with heap storage. It releases recursively and runs no program code. Core's static
//! drop elaboration (D-174) calls it at each `Drop`, and the emitter calls it where an
//! intrinsic or a binding pattern discards a value. Validator `E0923` guarantees that a
//! dropped place is initialised and is never used again, so no glue is reached twice for
//! one value.
use crate::layout::Layout;
use crate::{bad_core, GenResult};
use makoto_base::Span;
use makoto_core::{Program, Ty, TypeDef};
use std::collections::HashSet;

/// Whether a value of `ty` owns heap storage that a drop must release.
pub(crate) fn needs_drop(program: &Program, ty: &Ty) -> bool {
    owns_heap(program, ty, &mut Vec::new())
}

fn owns_heap(program: &Program, ty: &Ty, visiting: &mut Vec<Ty>) -> bool {
    match ty {
        Ty::Box(_) | Ty::Vec(_) | Ty::Shared(_) => true,
        Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::Atomic(_) | Ty::Task(_) | Ty::Slice(_) => false,
        Ty::MathInt | Ty::MathNat | Ty::Seq(_) | Ty::MathMap(..) | Ty::MathSet(_) => false,
        Ty::Mutex(t) | Ty::Option(t) => owns_heap(program, t, visiting),
        Ty::Array(t, n) => *n > 0 && owns_heap(program, t, visiting),
        Ty::Refined(_) | Ty::Struct(_) | Ty::Enum(_) => {
            // Recursion through Box and Vec answers before the cycle closes. A cycle that
            // does not pass through either is an ill-formed infinite type; refuse it later.
            if visiting.contains(ty) {
                return false;
            }
            visiting.push(ty.clone());
            let owns = match ty {
                Ty::Refined(id) => match program.types.get(id.index()) {
                    Some(TypeDef::Refine(r)) => owns_heap(program, &r.base, visiting),
                    _ => false,
                },
                Ty::Struct(id) => match program.types.get(id.index()) {
                    Some(TypeDef::Struct(s)) => s.fields.iter().any(|f| owns_heap(program, &f.ty, visiting)),
                    _ => false,
                },
                Ty::Enum(id) => match program.types.get(id.index()) {
                    Some(TypeDef::Enum(e)) => e.payloads.iter().flatten().any(|t| owns_heap(program, t, visiting)),
                    _ => false,
                },
                _ => unreachable!("matched above"),
            };
            visiting.pop();
            owns
        }
    }
}

/// The glue requested by the code generated so far, completed transitively by [`Self::finish`].
#[derive(Default)]
pub(crate) struct DropGlue {
    requested: HashSet<String>,
    // Generation order is the order of first request, which follows Core order.
    queue: Vec<(String, Ty)>,
    /// `void (*)(void *)` adapters for `mk_rt_detach`, by glue name.
    adapters: Vec<String>,
}

impl DropGlue {
    /// The statement releasing the value at the C lvalue `place` of type `ty`, or `None`
    /// when the type owns no heap storage.
    pub fn release(&mut self, layout: &mut Layout<'_>, ty: &Ty, place: &str, span: Span) -> GenResult<Option<String>> {
        Ok(self.function(layout, ty, span)?.map(|f| format!("{f}(&({place}));")))
    }

    /// The name of the glue of `ty`, if it owns heap storage.
    pub fn function(&mut self, layout: &mut Layout<'_>, ty: &Ty, span: Span) -> GenResult<Option<String>> {
        let program = layout.program();
        let mut ty = ty.base(program).clone();
        // `Option<Box<T>>` and `Option<Shared<T>>` are the pointer itself, and the pointer's
        // glue already ignores null.
        if layout.niche(&ty) {
            let Ty::Option(payload) = ty else { unreachable!("niche options are options") };
            ty = payload.base(program).clone();
        }
        if !needs_drop(program, &ty) {
            return Ok(None);
        }
        let name = format!("mk_drop_{}", layout.name(&ty, span)?);
        if self.requested.insert(name.clone()) {
            self.queue.push((name.clone(), ty));
        }
        Ok(Some(name))
    }

    /// A `void (*)(void *)` that releases a `ty` value, or `0` when nothing must be released.
    pub fn adapter(&mut self, layout: &mut Layout<'_>, ty: &Ty, span: Span) -> GenResult<String> {
        let Some(glue) = self.function(layout, ty, span)? else {
            return Ok("0".to_owned());
        };
        let name = glue.replacen("mk_drop_", "mk_dropv_", 1);
        if !self.adapters.contains(&glue) {
            self.adapters.push(glue);
        }
        Ok(name)
    }

    /// The prototypes and the definitions of every requested glue function.
    pub fn finish(mut self, layout: &mut Layout<'_>) -> GenResult<(String, String)> {
        let mut prototypes = String::new();
        let mut definitions = String::new();
        let mut next = 0;
        while let Some((name, ty)) = self.queue.get(next).cloned() {
            next += 1;
            let c = layout.name(&ty, Span::DUMMY)?;
            let body = self.body(layout, &ty)?;
            prototypes.push_str(&format!("static void {name}({c} *x);\n"));
            definitions.push_str(&format!("static void {name}({c} *x) {{\n{body}}}\n"));
        }
        for glue in &self.adapters {
            let c = glue.strip_prefix("mk_drop_").expect("glue names");
            let adapter = glue.replacen("mk_drop_", "mk_dropv_", 1);
            definitions.push_str(&format!("static void {adapter}(void *x) {{\n    {glue}(({c} *)x);\n}}\n"));
        }
        Ok((prototypes, definitions))
    }

    fn body(&mut self, layout: &mut Layout<'_>, ty: &Ty) -> GenResult<String> {
        let program = layout.program();
        let span = Span::DUMMY;
        let mut out = String::new();
        let mut line = |text: String| {
            out.push_str("    ");
            out.push_str(&text);
            out.push('\n');
        };
        match ty {
            Ty::Box(payload) => {
                let p = layout.name(payload, span)?;
                line(format!("{p} *p = *x;"));
                line("if (!p) return;".to_owned());
                if let Some(inner) = self.release(layout, payload, "*p", span)? {
                    line(inner);
                }
                line(format!("mk_heap_free(p, sizeof({p}), _Alignof({p}));"));
            }
            Ty::Vec(element) => {
                let p = layout.name(element, span)?;
                if let Some(inner) = self.release(layout, element, "x->ptr[i]", span)? {
                    line(format!("for (uint64_t i = 0; i < x->len; ++i) {inner}"));
                }
                line(format!("if (x->cap) mk_heap_free(x->ptr, x->cap * sizeof({p}), _Alignof({p}));"));
            }
            Ty::Shared(payload) => {
                let cell = format!("mk_rc_{}", layout.name(payload, span)?);
                line(format!("{cell} *p = *x;"));
                // The last owner observes the count reach zero and releases the payload.
                line("if (!p || MK_ATOMIC_FETCH_SUB(&p->rc, 1) != 1) return;".to_owned());
                if let Some(inner) = self.release(layout, payload, "p->value", span)? {
                    line(inner);
                }
                line(format!("mk_heap_free(p, sizeof({cell}), _Alignof({cell}));"));
            }
            Ty::Mutex(content) => {
                if let Some(inner) = self.release(layout, content, "x->value", span)? {
                    line(inner);
                }
            }
            Ty::Array(element, n) => {
                if let Some(inner) = self.release(layout, element, "x->data[i]", span)? {
                    line(format!("for (size_t i = 0; i < {n}; ++i) {inner}"));
                }
            }
            Ty::Option(payload) => {
                if let Some(inner) = self.release(layout, payload, "x->value", span)? {
                    line(format!("if (x->tag) {inner}"));
                }
            }
            Ty::Struct(id) => {
                let Some(TypeDef::Struct(s)) = program.types.get(id.index()) else {
                    return Err(bad_core(span, "drop of an unknown struct"));
                };
                for (i, field) in s.fields.iter().enumerate() {
                    if let Some(inner) = self.release(layout, &field.ty, &format!("x->f{i}"), span)? {
                        line(inner);
                    }
                }
            }
            Ty::Enum(id) => {
                let Some(TypeDef::Enum(e)) = program.types.get(id.index()) else {
                    return Err(bad_core(span, "drop of an unknown enum"));
                };
                for (k, payload) in e.payloads.iter().enumerate() {
                    let mut releases = Vec::new();
                    for (i, field) in payload.iter().enumerate() {
                        if let Some(inner) = self.release(layout, field, &format!("x->u.v{k}.f{i}"), span)? {
                            releases.push(inner);
                        }
                    }
                    if !releases.is_empty() {
                        line(format!("if (x->tag == UINT32_C({k})) {{ {} }}", releases.join(" ")));
                    }
                }
            }
            _ => return Err(bad_core(span, "drop glue for a type without heap storage")),
        }
        Ok(out)
    }
}
