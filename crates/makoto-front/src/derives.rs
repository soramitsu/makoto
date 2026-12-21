//! Structural derives expand to ordinary trait impls. They use the carried
//! trait declarations, never a same-named trait from a consumer's module.
//! Copies, field reads, invariants and postconditions go through the same
//! checks as in a handwritten impl.
use crate::fn_values::{arg, ident, item, path, value};
use makoto_base::Span;
use makoto_syntax::ast::*;

pub(crate) fn expand(file: &mut File) {
    let mut implementations = Vec::new();
    for declaration in &file.items {
        let name = match &declaration.kind {
            ItemKind::Struct(s) => &s.name,
            ItemKind::Enum(e) => &e.name,
            _ => continue,
        };
        let derives = declaration
            .attrs
            .iter()
            .filter(|a| a.name.name == "derive")
            .flat_map(|a| &a.args);
        let copy = derives.clone().any(|arg| arg.name == "Copy");
        for derive in derives {
            if !matches!(derive.name.as_str(), "Eq" | "Clone") {
                continue;
            }
            let span = derive.span;
            let trait_ref = TraitRef {
                path: Path {
                    prefix: Some(ident("std::cmp", span)),
                    name: derive.clone(),
                    span,
                },
                args: None,
                span,
            };
            let self_ty = Type {
                kind: TypeKind::Path(path(name)),
                span: name.span,
            };
            let mut items = Vec::new();
            if derive.name == "Clone" && !copy {
                let body = match &declaration.kind {
                    ItemKind::Struct(s) => clone_struct(s, span),
                    ItemKind::Enum(e) => clone_enum(e, span),
                    _ => unreachable!(),
                };
                items.push(clone_method(body, span));
            }
            let generated = ImplItem {
                generics: None,
                trait_ref: Some(trait_ref),
                self_ty,
                items,
            };
            implementations.push(item(ItemKind::Impl(generated), span));
        }
    }
    file.items.extend(implementations);
}

// A record need not itself be Copy when each field is. Reconstruct it in
// declaration order. An owner that cannot be copied out of a borrowed value
// must provide its own Clone implementation.
fn clone_struct(s: &StructItem, span: Span) -> ExprKind {
    let receiver = || {
        Box::new(Expr {
            kind: ExprKind::SelfValue,
            span,
        })
    };
    match &s.tuple {
        Some(types) => {
            let args = types
                .iter()
                .enumerate()
                .map(|(i, ty)| {
                    let kind = ExprKind::TupleField {
                        base: receiver(),
                        index: i as u32,
                        index_span: ty.span,
                    };
                    arg(
                        Expr {
                            kind,
                            span: ty.span,
                        },
                        None,
                    )
                })
                .collect();
            ExprKind::Call(Call {
                callee: path(&s.name),
                generics: None,
                args,
            })
        }
        None => {
            let fields = s
                .fields
                .iter()
                .map(|f| {
                    let kind = ExprKind::Field {
                        base: receiver(),
                        field: f.name.clone(),
                    };
                    FieldInit {
                        name: f.name.clone(),
                        value: Expr { kind, span: f.span },
                        span: f.span,
                    }
                })
                .collect();
            ExprKind::StructLit(StructLit {
                path: path(&s.name),
                fields,
                base: None,
            })
        }
    }
}

// Match in place so a borrowed enum is never moved. Reconstruct exactly
// the selected variant using the payload bindings from that arm.
fn clone_enum(e: &EnumItem, span: Span) -> ExprKind {
    let mut arms = Vec::new();
    for v in &e.variants {
        let path = Path {
            prefix: Some(e.name.clone()),
            name: v.name.clone(),
            span: v.span,
        };
        let (pattern, body) = match &v.fields {
            VariantFields::Unit => (
                PatternKind::Variant {
                    enum_name: e.name.clone(),
                    variant: v.name.clone(),
                },
                ExprKind::Path(path),
            ),
            VariantFields::Tuple(types) => {
                let mut elems = Vec::new();
                let mut args = Vec::new();
                for (i, ty) in types.iter().enumerate() {
                    let name = ident(format!("payload{i}"), ty.span);
                    args.push(arg(value(&name), None));
                    elems.push(Pattern {
                        kind: PatternKind::Binding {
                            mutable: None,
                            name,
                        },
                        span: ty.span,
                    });
                }
                (
                    PatternKind::TupleStruct {
                        path: path.clone(),
                        elems,
                    },
                    ExprKind::Call(Call {
                        callee: path,
                        generics: None,
                        args,
                    }),
                )
            }
            VariantFields::Named(decls) => {
                let mut fields = Vec::new();
                let mut values = Vec::new();
                for f in decls {
                    fields.push(FieldPattern {
                        name: f.name.clone(),
                        pattern: None,
                        span: f.span,
                    });
                    values.push(FieldInit {
                        name: f.name.clone(),
                        value: value(&f.name),
                        span: f.span,
                    });
                }
                (
                    PatternKind::Struct {
                        path: path.clone(),
                        fields,
                        rest: false,
                    },
                    ExprKind::StructLit(StructLit {
                        path,
                        fields: values,
                        base: None,
                    }),
                )
            }
        };
        arms.push(Arm {
            pattern: Pattern {
                kind: pattern,
                span: v.span,
            },
            body: Expr {
                kind: body,
                span: v.span,
            },
            comma: true,
            span: v.span,
        });
    }
    ExprKind::Match(MatchExpr {
        scrutinee: Box::new(Expr {
            kind: ExprKind::SelfValue,
            span,
        }),
        arms,
    })
}

fn clone_method(kind: ExprKind, span: Span) -> Item {
    let method = FnItem {
        constant: None,
        partial: None,
        name: ident("clone", span),
        generics: None,
        self_param: Some(SelfParam {
            kind: SelfKind::Ref,
            span,
        }),
        params: vec![],
        ret: Some(Type {
            kind: TypeKind::SelfType,
            span,
        }),
        clauses: vec![],
        body: Some(Block {
            stmts: vec![],
            tail: Some(Box::new(Expr { kind, span })),
            span,
        }),
    };
    item(ItemKind::Fn(method), span)
}

#[cfg(test)]
mod tests {
    use crate::{check_linked_package_with_std, codes, FrontOutput, LanguageProfile, Options};
    use makoto_interp::Interpreter;

    fn check(main: &str) -> Result<FrontOutput, makoto_base::Diagnostics> {
        let files = [
            ("src/main.mkt", main.as_bytes()),
            (
                "src/cmp.mkt",
                include_bytes!("../../../std/cmp.mkt").as_slice(),
            ),
            (
                "src/cmp.spec.mkt",
                include_bytes!("../../../std/cmp.spec.mkt").as_slice(),
            ),
        ];
        check_linked_package_with_std(
            LanguageProfile::V0_2,
            &files,
            &Options::default(),
            &["cmp".into()],
            &["cmp".into()].into(),
        )
    }

    #[test]
    fn structural_clone_preserves_values_without_granting_copy() {
        let source = r#"
            #[derive(Clone, Eq)] struct Pair { first: u8, second: u8 }
            #[derive(Clone, Eq)] struct PairTuple(u8, u8);
            fn duplicate<T: Clone + Eq>(x: &T) -> T ensures result == x { x.clone() }
            fn main() -> u8 {
                let v = Pair { first: 2, second: 3 };
                let w = duplicate(&v);
                let pair = PairTuple(v.first, w.second);
                let other = pair.clone();
                assert pair == other;
                other.1
            }
        "#;
        let out = check(source).unwrap();
        let result = Interpreter::new(&out.program)
            .unwrap()
            .run_entry(&mut Vec::new())
            .unwrap();
        assert!(result.run.contracts_ok());
        assert_eq!(result.exit_status, Some(3));
        assert!(check(&source.replace("let w = duplicate(&v);", "let w = v;")).is_err());
    }

    #[test]
    fn structural_clone_reconstructs_the_matching_variant() {
        let source = r#"
            #[derive(Clone, Eq)] enum Data { Empty, Pair(u8, u16), Named { x: u8 } }
            fn main() -> u8 {
                let a = Data::Empty;
                let b = Data::Pair(2, 5);
                let c = Data::Named { x: 7 };
                let x = a.clone();
                let y = b.clone();
                let z = c.clone();
                assert x == a && y == b && z == c;
                match z { Data::Named { x } => x, _ => 0 }
            }
        "#;
        let out = check(source).unwrap();
        let result = Interpreter::new(&out.program)
            .unwrap()
            .run_entry(&mut Vec::new())
            .unwrap();
        assert!(result.run.contracts_ok());
        assert_eq!(result.exit_status, Some(7));
    }

    #[test]
    fn derives_require_structural_equality_and_unique_implementations() {
        for (decl, code) in [
            (
                "#[derive(Eq)] struct Cell { handle: Mutex<u8> }",
                codes::BAD_OPERANDS,
            ),
            (
                "#[derive(Eq)] struct A {} impl cmp::Eq for A {}",
                codes::CONFLICTING_IMPLS,
            ),
            ("impl cmp::Eq for u32 {}", codes::ORPHAN_IMPL),
            ("use std::cmp; use std::cmp;", codes::DUPLICATE_DEFINITION),
        ] {
            let d = check(&format!("{decl} fn main() {{}}")).unwrap_err();
            assert!(d.iter().any(|e| e.code == code), "{decl}: {d:?}");
        }
    }
}
