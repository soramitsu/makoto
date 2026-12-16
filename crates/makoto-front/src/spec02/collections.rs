//! Finite specification collections (ch. 02 §11.1). Type arguments are
//! ordinary types and may themselves be mathematical types. Only the
//! methods below build collection nodes, so a spelling alone never
//! grants map semantics to a user-defined method.

use super::*;
use crate::env::{Ctx, Env};
use crate::types::Pos;
use ast::GenericArg::Type;

impl Env<'_> {
    pub(crate) fn collection_type(
        &mut self,
        cx: Ctx,
        name: &str,
        args: &ast::GenericArgs,
    ) -> R<Ty> {
        match (name, args.args.as_slice()) {
            ("Map", [Type(k), Type(v)]) => Ok(Ty::MathMap(
                Box::new(self.resolve_type(cx, k)?),
                Box::new(self.resolve_type(cx, v)?),
            )),
            ("Set", [Type(t)]) => Ok(Ty::MathSet(Box::new(self.resolve_type(cx, t)?))),
            _ => {
                let expected = if name == "Map" {
                    "two types"
                } else {
                    "one type"
                };
                self.err(
                    codes::WRONG_TYPE_ARGUMENT_COUNT,
                    args.span,
                    format!("`{name}` expects {expected}"),
                );
                Err(())
            }
        }
    }
}

impl ItemCx<'_, '_> {
    pub(crate) fn is_collection_empty(&self, c: &ast::Call) -> bool {
        self.env.v02()
            && c.callee.name.name == "empty"
            && c.callee.prefix.as_ref().is_some_and(|p| {
                matches!(p.name.as_str(), "Map" | "Set")
                    && !self.env.is_module(&p.name)
                    && self.env.lookup_local_ns(self.cx.module, &p.name).is_none()
            })
    }

    pub(crate) fn synth_empty(&mut self, c: &ast::Call) -> Option<Ty> {
        let name = &c.callee.prefix.as_ref()?.name;
        let args = c.generics.as_ref()?;
        self.env.quiet += 1;
        let ty = self.env.collection_type(self.cx, name, args).ok();
        self.env.quiet -= 1;
        ty
    }

    pub(crate) fn collection_empty(
        &mut self,
        c: &ast::Call,
        hint: Option<&Ty>,
        span: Span,
    ) -> R<Spec> {
        let name = &c.callee.prefix.as_ref().ok_or(())?.name;
        if !c.args.is_empty() {
            self.err(
                codes::BAD_ARGUMENTS,
                span,
                format!("`{name}::empty` takes no arguments"),
            );
            return Err(());
        }
        let ty = match &c.generics {
            Some(args) => Some(self.env.collection_type(self.cx, name, args)?),
            None => hint.cloned(),
        };
        let (kind, ty) = match (name.as_str(), ty) {
            ("Map", Some(t @ Ty::MathMap(..))) => (SpecKind::MapEmpty, t),
            ("Set", Some(t @ Ty::MathSet(_))) => (SpecKind::SetEmpty, t),
            _ => {
                self.err(
                    codes::CANNOT_INFER,
                    span,
                    format!("cannot infer the type of `{name}::empty()`"),
                );
                return Err(());
            }
        };
        if !self.env.check_formation(&ty, Pos::Spec, span) {
            return Err(());
        }
        Ok(sp(kind, ty, span))
    }

    pub(crate) fn synth_collection_method(&mut self, c: &ast::MethodCall) -> Option<Ty> {
        let ty = self
            .spec_synth(&c.receiver)
            .or_else(|| self.insert_type(c))?;
        match (&ty, c.method.name.as_str()) {
            (Ty::MathMap(..) | Ty::MathSet(_), "insert" | "remove") => Some(ty),
            (Ty::MathMap(_, v), "get") => Some(Ty::Option(v.clone())),
            (Ty::MathMap(k, _), "dom") => Some(Ty::MathSet(k.clone())),
            (Ty::MathMap(..), "contains_key") | (Ty::MathSet(_), "contains") => Some(Ty::Bool),
            _ => None,
        }
    }

    // An otherwise untyped empty literal can learn its type from a
    // well-typed insertion. An outer expected type still takes priority.
    fn insert_type(&mut self, c: &ast::MethodCall) -> Option<Ty> {
        if c.method.name != "insert" {
            return None;
        }
        match c.args.as_slice() {
            [key, value] => Some(Ty::MathMap(
                Box::new(self.spec_synth(&key.expr)?),
                Box::new(self.spec_synth(&value.expr)?),
            )),
            [elem] => Some(Ty::MathSet(Box::new(self.spec_synth(&elem.expr)?))),
            _ => None,
        }
    }

    pub(crate) fn collection_method(
        &mut self,
        c: &ast::MethodCall,
        hint: Option<&Ty>,
        span: Span,
        m: SMode,
    ) -> R<Spec> {
        let method = c.method.name.as_str();
        let expected = match method {
            "insert" | "remove" => hint.cloned().or_else(|| self.insert_type(c)),
            _ => None,
        };
        let recv = self.spec(&c.receiver, expected.as_ref(), m)?;
        let ty = recv.ty.clone();
        let base = Box::new(recv);
        if c.generics.is_some() || c.args.iter().any(|a| a.borrow.is_some()) {
            self.err(
                codes::BAD_ARGUMENTS,
                span,
                "a collection operation accepts only specification values",
            );
            return Err(());
        }
        let mut arg = |a: &ast::Arg, ty| self.spec_at(&a.expr, ty, m).map(Box::new);
        let (kind, result) = match (&ty, method, c.args.as_slice()) {
            (Ty::MathMap(k, v), "insert", [x, y]) => {
                (SpecKind::MapInsert(base, arg(x, k)?, arg(y, v)?), ty)
            }
            (Ty::MathMap(k, _), "remove", [x]) => (SpecKind::MapRemove(base, arg(x, k)?), ty),
            (Ty::MathMap(k, v), "get", [x]) => {
                (SpecKind::MapGet(base, arg(x, k)?), Ty::Option(v.clone()))
            }
            (Ty::MathMap(k, _), "dom", []) => (SpecKind::MapDom(base), Ty::MathSet(k.clone())),
            (Ty::MathMap(k, _), "contains_key", [x]) => {
                let domain = sp(
                    SpecKind::MapDom(base),
                    Ty::MathSet(k.clone()),
                    c.receiver.span,
                );
                (
                    SpecKind::SetContains(Box::new(domain), arg(x, k)?),
                    Ty::Bool,
                )
            }
            (Ty::MathSet(t), "insert", [x]) => (SpecKind::SetInsert(base, arg(x, t)?), ty),
            (Ty::MathSet(t), "remove", [x]) => (SpecKind::SetRemove(base, arg(x, t)?), ty),
            (Ty::MathSet(t), "contains", [x]) => {
                (SpecKind::SetContains(base, arg(x, t)?), Ty::Bool)
            }
            _ => {
                let name = self.env.ty_str(&ty);
                self.err(
                    codes::BAD_ARGUMENTS,
                    c.method.span,
                    format!(
                        "no specification operation `{method}` of `{name}` with {} arguments",
                        c.args.len()
                    ),
                );
                return Err(());
            }
        };
        Ok(sp(kind, result, span))
    }
}
