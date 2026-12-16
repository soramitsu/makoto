//! A record with one optional, owned link has a finite default and a structural recursion
//! principle. Its base predicate checks all fields. Any refinement of the linked record is
//! checked separately at each edge, just as for the outermost value in `wf`.

use super::*;
use crate::names::U_PRINT;
use makoto_base::Diagnostic;

pub(crate) struct Tail {
    field: usize,
    predicate: Option<TypeId>,
    pub(crate) name: &'static str,
}

/// Helpers precede all spec functions. A typed quantifier can introduce further `wf`
/// references through its binders, including a circular reference to this very helper.
fn check_predicate(r: &RefineDef, span: Span) -> R<()> {
    let mut unsupported = false;
    makoto_validate::build::visit_spec(&r.pred, &mut |e| {
        unsupported |= matches!(e.kind, SpecKind::Call(..) | SpecKind::Forall(..) | SpecKind::Exists(..));
    });
    if unsupported {
        return Err(shape(span, "a recursive record's field predicate calls a spec function or binds a quantifier"));
    }
    Ok(())
}

/// Reject additional paths to the root and fields whose contents are erased by the
/// logic. Follow nested field and payload types too, visiting a shared dependency once.
fn check_field(p: &Program, root: TypeId, ty: &Ty, seen: &mut BTreeSet<usize>, span: Span) -> R<()> {
    match ty {
        Ty::Mutex(_) | Ty::Atomic(_) | Ty::Task(_) => {
            return Err(shape(span, "a recursive record containing a cell or task handle"));
        }
        Ty::Struct(id) if *id == root => return Err(shape(span, "a recursive type with more than one self link")),
        Ty::Struct(id) if seen.insert(id.index()) => {
            for field in &struct_def(p, *id, span)?.fields {
                check_field(p, root, &field.ty, seen, span)?;
            }
        }
        Ty::Enum(id) if seen.insert(id.index()) => {
            let e = enum_def(p, *id, span)?;
            for k in 0..e.variants.len() as u32 {
                for field in e.payload(k) {
                    check_field(p, root, field, seen, span)?;
                }
            }
        }
        Ty::Refined(id) if seen.insert(id.index()) => {
            let r = refine_def(p, *id, span)?;
            check_predicate(r, span)?;
            check_field(p, root, &r.base, seen, span)?;
        }
        Ty::MathMap(k, v) => {
            check_field(p, root, k, seen, span)?;
            check_field(p, root, v, seen, span)?;
        }
        Ty::Option(e) | Ty::Array(e, _) | Ty::Seq(e) | Ty::Slice(e) | Ty::Vec(e)
        | Ty::Box(e) | Ty::Shared(e) | Ty::MathSet(e) => check_field(p, root, e, seen, span)?,
        Ty::Struct(_) | Ty::Enum(_) | Ty::Refined(_) | Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::MathInt | Ty::MathNat => {}
    }
    Ok(())
}

/// Recognize exactly `Option<Box<Self>>`, with at most one named refinement immediately
/// around the base record. All other cycles still reach `guarded` or the declaration check.
pub(crate) fn tail(p: &Program, id: TypeId, s: &StructDef) -> R<Option<Tail>> {
    for (field, f) in s.fields.iter().enumerate() {
        let Ty::Option(el) = &f.ty else { continue };
        let Ty::Box(child) = el.as_ref() else { continue };
        let predicate = match child.as_ref() {
            Ty::Struct(base) if *base == id => None,
            Ty::Refined(rid) => {
                let r = refine_def(p, *rid, s.span)?;
                if r.base != Ty::Struct(id) {
                    continue;
                }
                check_predicate(r, s.span)?;
                Some(*rid)
            }
            _ => continue,
        };
        let mut seen = BTreeSet::new();
        for (i, other) in s.fields.iter().enumerate() {
            if i != field {
                check_field(p, id, &other.ty, &mut seen, s.span)?;
            }
        }
        let m = names::ident(&s.name.module, "module", s.span)?;
        let n = names::type_component(&s.name.name, s.origin, s.span)?;
        return Ok(Some(Tail { field, predicate, name: intern(format!("MakotoPkg.m_{m}.wf_{n}")) }));
    }
    Ok(None)
}

/// The same child claim goes in the inline option guard and in the structural step.
fn child_wf(p: &Program, tail: &Tail, child: &Term, span: Span) -> R<Term> {
    let base = app1(tail.name, child.clone());
    match tail.predicate {
        Some(rid) => Ok(conj(vec![base, pred_claim(p, Pred::Named(rid), child, span)?])),
        None => Ok(base),
    }
}

pub(crate) fn struct_wf(p: &Program, s: &StructDef, tail: Tail, e: &Term, depth: u32, span: Span) -> R<Term> {
    let mut parts = Vec::new();
    for (i, f) in s.fields.iter().enumerate() {
        let fname = format!("f_{}", names::field_component(s, i, span)?);
        let field = Term::Proj(Box::new(e.clone()), fname);
        if i == tail.field {
            let Ty::Option(el) = &f.ty else { return Err(shape(span, "a non-option recursive link")) };
            let b = Bv::new(format!("w{depth}"));
            let body = child_wf(p, &tail, &b.var(), span)?;
            parts.push(quant_guarded(b.clone(), carrier(p, el, span)?, vec![eq(field, app1("some", b.var()))], body));
        } else {
            parts.push(wf(p, &f.ty, &field, depth, span)?);
        }
    }
    Ok(conj(parts))
}

/// Destructure the entire record to make the decrease on the nested option explicit to
/// Lean. The sole recursive call is on the payload bound by the `some` constructor.
pub(crate) fn helper(p: &Program, id: TypeId, s: &StructDef, tail: Tail) -> R<String> {
    let span = s.span;
    guarded(Expanding::Wf, id, span, || {
        let mut pr = Printer::new();
        let local = tail.name.strip_prefix("MakotoPkg.").ok_or_else(|| shape(span, "a malformed recursive helper name"))?;
        pr.push_str(&format!("def {local} (x : "));
        pr.carrier(&named(p, id, span)?);
        pr.push_str(") : Prop :=\n  match x with\n");
        for present in [false, true] {
            let mut parts = Vec::new();
            let mut pattern = Vec::new();
            for (i, f) in s.fields.iter().enumerate() {
                if i == tail.field {
                    if present {
                        let child = Bv::new("child");
                        pattern.push(format!("some {}", pr.open(&child)));
                        parts.push(child_wf(p, &tail, &child.var(), span)?);
                    } else {
                        pattern.push("none".into());
                    }
                } else {
                    let value = Bv::new(format!("_a{i}"));
                    pattern.push(pr.open(&value));
                    parts.push(wf(p, &f.ty, &value.var(), 0, span)?);
                }
            }
            pr.push_str(&format!("  | ⟨{}⟩ => ", pattern.join(", ")));
            pr.term(&conj(parts)).map_err(|e| Diagnostic::error(U_PRINT, span, e.0))?;
            pr.push_str("\n");
            pr.close(pattern.len() - usize::from(!present));
        }
        pr.push_str("termination_by structural x\n");
        Ok(pr.finish())
    })
}

#[cfg(test)]
mod tests {
    use crate::{emit_with_jobs, enumerate_with, LeanBundle, Rules};
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};

    fn bundle(source: &str) -> Result<LeanBundle, Vec<makoto_base::Diagnostic>> {
        let p = check_linked_package_as(
            LanguageProfile::V0_2, &[("src/main.mkt", source.as_bytes())], &Options::default(), &[],
        ).unwrap().program;
        makoto_validate::validate(&p).unwrap();
        let obs = enumerate_with(&p, Rules::V2)?;
        emit_with_jobs(&p, &obs, 1)
    }

    #[test]
    fn recursive_record_guards_the_child_and_checks_both_sides_of_the_link() {
        let b = bundle("
            struct Node { word: u8, tail: Option<Box<Node>>, depth: u16 }
            fn read(n: &Node) { assert n.word < 5; }
            fn main() {}").unwrap();
        let d = &b.defs;
        assert!(d.contains("instance : DecidableEq MakotoPkg.m_main.T_Node := Classical.typeDecidableEq _"), "{d}");
        assert!(d.contains("def m_main.wf_Node (x : MakotoPkg.m_main.T_Node) : Prop :="), "{d}");
        assert!(d.contains("termination_by structural x"), "{d}");
        for tag in ["none", "some child"] {
            let branch = d.lines().find(|line| line.starts_with(&format!("  | ⟨_a0, {tag}, _a2⟩ => "))).unwrap();
            assert!(branch.contains("_a0 ≤ (255 : Int)") && branch.contains("_a2 ≤ (65535 : Int)"), "{branch}");
            assert_eq!(branch.contains("MakotoPkg.m_main.wf_Node child"), tag == "some child", "{branch}");
        }
        let g = &b.goals;
        assert!(g.contains("(x0_n.f_tail = (some w0)) → (MakotoPkg.m_main.wf_Node w0)"), "{g}");
        assert!(g.contains("x0_n.f_word < (5 : Int)"), "{g}");
    }

    #[test]
    fn recursive_refinement_is_checked_at_the_root_and_at_every_link() {
        let b = bundle("
            struct Node { depth: u64, rest: Option<Box<Node>> }
                invariant |n| match n.rest { Some(r) => r.depth < n.depth, None => true, }
            fn read(n: &Node) { assert n.depth > 0; }
            fn main() {}").unwrap();
        let step = b.defs.lines().find(|line| line.starts_with("  | ⟨_a0, some child⟩ => ")).unwrap();
        assert!(step.contains(".wf_") && step.contains("match child.f_rest with") && step.contains(".f_depth < child.f_depth"), "{step}");
        let g = &b.goals;
        assert!(g.contains("x0_n.f_rest = (some w0)") && g.contains("match w0.f_rest with"), "{g}");
        assert!(g.contains(".f_depth < w0.f_depth") && g.contains(".f_depth < x0_n.f_depth"), "{g}");
    }

    #[test]
    fn unsupported_recursive_declarations_fail_even_when_unused() {
        for (decl, reason) in [
            ("struct Node { a: Option<Box<Node>>, b: Option<Box<Node>> }", "more than one self link"),
            ("struct Node { items: Vec<Node> }", "without a single Option<Box<Self>> field"),
            ("struct Node { rest: Option<Box<Other>> } struct Other { rest: Option<Box<Node>> }", "a cycle"),
            ("struct Node { rest: Option<Box<Node>>, guard: Shared<Mutex<u8>> }", "cell or task handle"),
            ("struct Node { rest: Option<Box<Node>>, chain: Vec<Node> }", "more than one self link"),
        ] {
            let errors = bundle(&format!("{decl} fn main() {{}}")).unwrap_err();
            assert!(errors.iter().any(|d| d.message.contains(reason)), "{decl}: {errors:?}");
        }
    }

    #[test]
    fn recursive_helper_refuses_a_forward_spec_reference_in_core() {
        use makoto_core::{SpecFnId, SpecKind, TypeDef};
        let mut p = check_linked_package_as(
            LanguageProfile::V0_2, &[("src/main.mkt", b"
                spec fn ok() -> bool { true }
                struct Node { rest: Option<Box<Node>>, n: u8 } invariant |x| x.n > 0
                fn main() {}")], &Options::default(), &[],
        ).unwrap().program;
        let r = p.types.iter_mut().find_map(|def| match def {
            TypeDef::Refine(r) => Some(r),
            _ => None,
        }).unwrap();
        r.pred.kind = SpecKind::Call(SpecFnId(0), vec![]);
        let err = crate::defs::defs_text(&p).unwrap_err();
        assert!(err.message.contains("calls a spec function"), "{err:?}");
    }
}
