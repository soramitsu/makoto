//! A single explicit specialization of a nominal record (01 §8.5).
//!
//! Each declaration has one Core type id. Before field resolution, an
//! inherent impl in the defining module must supply the substitution.
//! Every other use, including companion impls, is checked against that
//! substitution. Supporting multiple layouts would require distinct
//! Core type ids and dispatch tables for each of them.

use super::*;
use crate::env::{Def, TypeSrc};
use makoto_syntax::codes::Unsupported;

impl Env<'_> {
    pub(crate) fn collect_record_instances(&mut self) {
        if !self.v02() {
            return;
        }
        for idx in 0..self.types.len() {
            let TypeSrc::Struct(s) = self.types[idx].kind else {
                continue;
            };
            let Some(g) = &s.generics else { continue };
            let _ = self.ensure_record(idx, g);
        }
    }

    // A specialization may itself refer to a later one, possibly through
    // an alias. Complete its dependencies first and refuse cycles.
    fn ensure_record(&mut self, idx: usize, params: &ast::Generics) -> R<()> {
        match self.mono.record_args.get(&idx) {
            Some(Lazy::Done(_)) => return Ok(()),
            Some(Lazy::Failed) => return Err(()),
            Some(Lazy::Busy) => {
                self.err(
                    codes::TYPE_CYCLE,
                    params.span,
                    "cyclic record specialization",
                );
                return Err(());
            }
            _ => {}
        }
        if self.mono.active_records == MAX_DEPTH {
            self.err(
                codes::INSTANTIATION_LIMIT,
                params.span,
                "a record instantiation chain exceeds 64",
            );
            return Err(());
        }
        self.mono.record_args.insert(idx, Lazy::Busy);
        self.mono.active_records += 1;
        let result = self.record_bindings(idx, params);
        self.mono.active_records -= 1;
        let bindings = match result {
            Ok(b) => b,
            Err(()) => {
                self.mono.record_args.insert(idx, Lazy::Failed);
                return Err(());
            }
        };
        // Earlier specializations and aliases can hide dependencies from
        // the active stack. Include those when enforcing the same limit.
        let depth = 1 + bindings
            .iter()
            .map(|(_, arg)| match arg {
                Argument::Type(t) => self.record_depth(t),
                Argument::Length(_) => 0,
            })
            .max()
            .unwrap_or(0);
        if depth > MAX_DEPTH {
            self.err(
                codes::INSTANTIATION_LIMIT,
                params.span,
                "a record instantiation chain exceeds 64",
            );
            self.mono.record_args.insert(idx, Lazy::Failed);
            return Err(());
        }
        self.mono
            .record_args
            .insert(idx, Lazy::Done((bindings, depth)));
        self.mono.record_order.push((idx, self.synth.len()));
        Ok(())
    }

    fn record_depth(&self, ty: &Ty) -> usize {
        match ty {
            Ty::Struct(id) | Ty::Enum(id) => match self.synth_of(*id) {
                Some(SynthType::Result(ok, err)) => {
                    self.record_depth(ok).max(self.record_depth(err))
                }
                Some(SynthType::Tuple(ts)) => {
                    ts.iter().map(|t| self.record_depth(t)).max().unwrap_or(0)
                }
                _ => self
                    .user_type(*id)
                    .and_then(|idx| self.mono.record_args.get(&idx)?.done())
                    .map_or(0, |(_, depth)| *depth),
            },
            Ty::Array(t, _)
            | Ty::Option(t)
            | Ty::Box(t)
            | Ty::Vec(t)
            | Ty::Shared(t)
            | Ty::Mutex(t)
            | Ty::Atomic(t)
            | Ty::Task(t) => self.record_depth(t),
            _ => 0,
        }
    }

    fn record_bindings(&mut self, idx: usize, params: &ast::Generics) -> R<Bindings> {
        let src = self.types[idx].src;
        self.check_parameters(src.ctx(), params);
        let candidate = self.impls.iter().find_map(|imp| {
            let T::Instance { path, args } = &imp.imp.self_ty.kind else {
                return None;
            };
            (imp.module == src.module
                && imp.imp.trait_ref.is_none()
                && (src.role != ast::FileRole::Spec || imp.role == ast::FileRole::Spec)
                && path.prefix.is_none()
                && path.name.name == self.types[idx].name)
                .then_some((imp.role, args))
        });
        let Some((role, args)) = candidate else {
            self.err(Unsupported::Generics.code(), params.span,
                "not yet supported by this 0.2 front end: a generic record without a concrete inherent impl in its declaring interface");
            return Err(());
        };
        let cx = Ctx { role, ..src.ctx() };
        let bindings = self.bind_explicit(cx, params, args)?;
        for (_, arg) in &bindings {
            if let Argument::Type(ty) = arg {
                if !self.check_formation(ty, Pos::Field, args.span) {
                    return Err(());
                }
            }
        }
        Ok(bindings)
    }

    /// Merge record and synthetic-type naming in dependency order. All
    /// types used in the canonical text of an argument already have names.
    pub(crate) fn name_record_instances(
        &mut self,
        program: &mut Program,
        mut name_synth: impl FnMut(&Self, &mut Program, usize),
    ) {
        let mut next = 0;
        for &(idx, end) in &self.mono.record_order {
            for k in next..end {
                name_synth(self, program, k);
            }
            next = end;
            let id = self.types[idx].core.expect("nominal record");
            let (args, _) = self.mono.record_args[&idx]
                .done()
                .expect("completed record");
            let parts = args
                .iter()
                .map(|(_, arg)| match arg {
                    Argument::Type(t) => names::canonical_type(program, t),
                    Argument::Length(n) => n.to_string(),
                })
                .collect::<Vec<_>>();
            let name = names::instance_name(&self.types[idx].name, &parts);
            let makoto_core::TypeDef::Struct(s) = &mut program.types[id.index()] else {
                unreachable!()
            };
            s.name.name = name.clone();
            self.types[idx].name = name;
        }
        for k in next..self.synth.len() {
            name_synth(self, program, k);
        }
    }

    pub(crate) fn record_instance(
        &mut self,
        cx: Ctx,
        path: &ast::Path,
        args: &ast::GenericArgs,
    ) -> R<Ty> {
        let Def::Type(idx) = self.resolve_item(cx, path)? else {
            self.err(
                codes::NOT_A_TYPE,
                path.span,
                "expected a parameterized record type",
            );
            return Err(());
        };
        let params = match self.types[idx].kind {
            TypeSrc::Struct(s) => s.generics.as_ref(),
            _ => None,
        };
        let Some(g) = params else {
            self.err(
                codes::WRONG_TYPE_ARGUMENT_COUNT,
                args.span,
                "this type takes no generic arguments",
            );
            return Err(());
        };
        self.ensure_record(idx, g)?;
        let bindings = self.bind_explicit(cx, g, args)?;
        if self.mono.record_args[&idx].done().map(|(args, _)| args) != Some(&bindings) {
            self.err(codes::TYPE_MISMATCH, args.span,
                "the arguments must match the record's concrete specialization in its defining module");
            return Err(());
        }
        self.type_of_def(idx, path.span)
    }
}
