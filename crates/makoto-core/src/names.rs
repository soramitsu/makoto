//! [0.2] Names of instances and synthetic items (`kotowari/03-core.md` §6.1, plan §1.5).
//!
//! [`canonical_type`] is the only producer of canonical type text. The front end, the
//! printer, Ukehi's names and the C back end's comments all call it, so an instance has one
//! name everywhere. The other functions assemble item names from canonical texts.
//!
//! The names are injective because `<`, `>`, `{`, `}`, `#`, `,`, `(` and spaces cannot occur
//! in identifiers. A 0.1 program contains none of them, so nothing here is used by 0.1
//! lowering.

use crate::{Program, Ty, TypeDef, TypeOrigin};

/// The canonical text of a type (03 §6.1): scalars by keyword, nominal types as
/// `module::Name` (an instance's `Name` already carries its own arguments), `[T;N]`, `[T]`,
/// tuples (structs with origin `Tuple`) as `(A,B)`, the built-in generic types as
/// `Option<T>`, `Box<T>`, `Vec<T>`, `Shared<T>`, `Mutex<T>`, `Atomic<T>`, `Task<T>`, and no
/// spaces anywhere. `()` is the unit type.
///
/// Type arguments are executable, so the specification types never occur in a name. They
/// are written `int`, `nat`, `Seq<T>`, `Map<K,V>` and `Set<T>` so that the function is
/// total.
///
/// Panics if a `TypeId` is out of range for `program`, like [`Program::ty`].
pub fn canonical_type(program: &Program, ty: &Ty) -> String {
    let mut out = String::new();
    write_type(program, ty, &mut out);
    out
}

fn write_type(program: &Program, ty: &Ty, out: &mut String) {
    let wrap = |head: &str, inner: &Ty, out: &mut String| {
        out.push_str(head);
        out.push('<');
        write_type(program, inner, out);
        out.push('>');
    };
    match ty {
        Ty::Unit => out.push_str("()"),
        Ty::Bool => out.push_str("bool"),
        Ty::Int(t) => out.push_str(t.name()),
        Ty::Array(t, n) => {
            out.push('[');
            write_type(program, t, out);
            out.push(';');
            out.push_str(&n.to_string());
            out.push(']');
        }
        Ty::Slice(t) => {
            out.push('[');
            write_type(program, t, out);
            out.push(']');
        }
        Ty::Option(t) => wrap("Option", t, out),
        Ty::Struct(id) | Ty::Enum(id) | Ty::Refined(id) => match program.ty(*id) {
            TypeDef::Struct(s) if s.origin == Some(TypeOrigin::Tuple) => {
                out.push('(');
                for (k, field) in s.fields.iter().enumerate() {
                    if k > 0 {
                        out.push(',');
                    }
                    write_type(program, &field.ty, out);
                }
                out.push(')');
            }
            def => {
                let name = def.name();
                out.push_str(&name.module);
                out.push_str("::");
                out.push_str(&name.name);
            }
        },
        Ty::MathInt => out.push_str("int"),
        Ty::BigInt => out.push_str("BigInt"),
        Ty::BigUint => out.push_str("BigUint"),
        Ty::MathNat => out.push_str("nat"),
        Ty::Seq(t) => wrap("Seq", t, out),
        Ty::Box(t) => wrap("Box", t, out),
        Ty::Vec(t) => wrap("Vec", t, out),
        Ty::Shared(t) => wrap("Shared", t, out),
        Ty::Mutex(t) => wrap("Mutex", t, out),
        Ty::Atomic(t) => wrap("Atomic", t, out),
        Ty::Task(t) => wrap("Task", t, out),
        Ty::MathMap(k, v) => {
            out.push_str("Map<");
            write_type(program, k, out);
            out.push(',');
            write_type(program, v, out);
            out.push('>');
        }
        Ty::MathSet(t) => wrap("Set", t, out),
    }
}

/// `name<A1,A2>` from a source name and canonical argument texts; just `name` when there are
/// no arguments. Used for monomorphised items and for intrinsic records
/// (`vec_try_reserve<u8>`, plan §1.2).
pub fn instance_name<S: AsRef<str>>(source: &str, args: &[S]) -> String {
    if args.is_empty() {
        return source.to_owned();
    }
    let mut out = String::with_capacity(source.len() + 2 + args.iter().map(|a| a.as_ref().len() + 1).sum::<usize>());
    out.push_str(source);
    out.push('<');
    for (k, a) in args.iter().enumerate() {
        if k > 0 {
            out.push(',');
        }
        out.push_str(a.as_ref());
    }
    out.push('>');
    out
}

/// [`instance_name`] with the arguments given as types.
pub fn instance_name_of(program: &Program, source: &str, args: &[Ty]) -> String {
    let texts: Vec<String> = args.iter().map(|t| canonical_type(program, t)).collect();
    instance_name(source, &texts)
}

/// `<Type as module::Trait>::method`: an impl method. `self_ty` is the canonical text of
/// the implementing type, `trait_path` the trait as `module::Trait` with its own arguments.
pub fn impl_method_name(self_ty: &str, trait_path: &str, method: &str) -> String {
    format!("<{self_ty} as {trait_path}>::{method}")
}

/// `Type::method`: an inherent method. `self_ty` is the canonical text of the type.
pub fn inherent_method_name(self_ty: &str, method: &str) -> String {
    format!("{self_ty}::{method}")
}

/// `<enclosing item>::{closure#k}`: a closure's environment struct and body function, `k`
/// counting the closures of the enclosing item from 0 in pre-order.
pub fn closure_name(enclosing: &str, k: u32) -> String {
    format!("{enclosing}::{{closure#{k}}}")
}

/// `{fn#d}`: the defunctionalised enum of a function type, where `d` is the first 16
/// lower-case hex digits of the digest of the function type's canonical text, given here
/// as `digest_hex` (at least 16 lower-case hex digits). Ch. 03 §6.1 does not fix the digest
/// function or the canonical text of a function type; the front end (plan lane L3)
/// computes `digest_hex`.
///
/// Panics if `digest_hex` is shorter than 16 characters or not lower-case hex.
pub fn fn_type_name(digest_hex: &str) -> String {
    let d = digest_hex.get(..16).expect("at least 16 hex digits");
    assert!(
        d.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        "lower-case hex digits expected, got {d:?}"
    );
    format!("{{fn#{d}}}")
}

/// `{fn#d}::call`: the dispatch function of a function type's defunctionalised enum.
pub fn fn_type_call_name(digest_hex: &str) -> String {
    format!("{}::call", fn_type_name(digest_hex))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{EnumDef, FieldDef, IntTy, QName, RefineDef, Span, StructDef, TypeId};
    use crate::{Spec, SpecKind};

    fn program(types: Vec<TypeDef>) -> Program {
        Program {
            package: "p".into(),
            files: vec![],
            types,
            consts: vec![],
            spec_fns: vec![],
            lemmas: vec![],
            fns: vec![],
            examples: vec![],
            entry: None,
        }
    }

    fn strukt(module: &str, name: &str, fields: Vec<Ty>, origin: Option<TypeOrigin>) -> TypeDef {
        TypeDef::Struct(StructDef {
            name: QName::new(module, name),
            fields: fields
                .into_iter()
                .enumerate()
                .map(|(k, ty)| FieldDef { name: k.to_string(), ty })
                .collect(),
            copy: true,
            linear: false,
            origin,
            span: Span::DUMMY,
        })
    }

    #[test]
    fn canonical_texts() {
        let u8t = Ty::Int(IntTy::U8);
        let p = program(vec![
            strukt("main", "Key", vec![u8t.clone()], None),
            strukt("@tuple", "(u8,main::Key)", vec![u8t.clone(), Ty::Struct(TypeId(0))], Some(TypeOrigin::Tuple)),
            TypeDef::Enum(EnumDef {
                name: QName::new("lib", "Pair<u8,main::Key>"),
                variants: vec!["A".into()],
                payloads: vec![],
                origin: Some(TypeOrigin::Instance),
                span: Span::DUMMY,
            }),
            TypeDef::Refine(RefineDef {
                name: QName::new("main", "Small"),
                base: u8t.clone(),
                pred: Spec { kind: SpecKind::Bool(true), ty: Ty::Bool, span: Span::DUMMY },
                span: Span::DUMMY,
            }),
        ]);
        let b = |t: Ty| Box::new(t);
        let cases = [
            (Ty::Unit, "()"),
            (Ty::Bool, "bool"),
            (Ty::Int(IntTy::U128), "u128"),
            (Ty::Array(b(u8t.clone()), 32), "[u8;32]"),
            (Ty::Slice(b(Ty::Struct(TypeId(0)))), "[main::Key]"),
            (Ty::Struct(TypeId(1)), "(u8,main::Key)"),
            (Ty::Enum(TypeId(2)), "lib::Pair<u8,main::Key>"),
            (Ty::Refined(TypeId(3)), "main::Small"),
            (Ty::Option(b(Ty::Box(b(u8t.clone())))), "Option<Box<u8>>"),
            (Ty::Vec(b(Ty::Shared(b(Ty::Mutex(b(Ty::Atomic(b(u8t.clone())))))))), "Vec<Shared<Mutex<Atomic<u8>>>>"),
            (Ty::Task(b(Ty::Unit)), "Task<()>"),
            (Ty::MathMap(b(Ty::MathInt), b(Ty::MathSet(b(Ty::MathNat)))), "Map<int,Set<nat>>"),
            (Ty::Seq(b(u8t.clone())), "Seq<u8>"),
        ];
        for (ty, text) in cases {
            assert_eq!(canonical_type(&p, &ty), text);
        }
        assert_eq!(instance_name_of(&p, "swap", &[Ty::Int(IntTy::U64)]), "swap<u64>");
        assert_eq!(instance_name_of(&p, "Pair", &[u8t, Ty::Struct(TypeId(0))]), "Pair<u8,main::Key>");
    }

    #[test]
    fn synthetic_names() {
        assert_eq!(instance_name::<&str>("f", &[]), "f");
        assert_eq!(instance_name("vec_try_reserve", &["u8"]), "vec_try_reserve<u8>");
        assert_eq!(impl_method_name("main::Key", "cmp::Ord", "cmp"), "<main::Key as cmp::Ord>::cmp");
        assert_eq!(inherent_method_name("Vec<u8>", "len"), "Vec<u8>::len");
        assert_eq!(closure_name("main::run", 2), "main::run::{closure#2}");
        assert_eq!(fn_type_name("0123456789abcdef0123"), "{fn#0123456789abcdef}");
        assert_eq!(fn_type_call_name("0123456789abcdef"), "{fn#0123456789abcdef}::call");
    }

    #[test]
    #[should_panic]
    fn fn_type_name_refuses_upper_case() {
        fn_type_name("0123456789ABCDEF");
    }
}
