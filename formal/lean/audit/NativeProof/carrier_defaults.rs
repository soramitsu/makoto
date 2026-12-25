// Public API replay of the two actual datatype consumers. Output is the exact
// emitted declaration module and original/reduced expressions for Lean.
use makoto_base::Span;
use makoto_core::{IntTy, Spec, SpecKind, Ty, TypeId};
use makoto_validate::build::ProgramBuilder;
use std::{env,fs,path::Path};
use ukehi::term::{app1, eq, int, seq_get, term_text, Bv, Carrier, Spelling, Term};
use ukehi::{DefinitionBodies, Goal};

fn named(name: &str) -> Carrier { Carrier::Named { module: "sample".into(), name:name.into() } }
fn ctor(variant:&str) -> Term {
    Term::Ctor {module:"sample".into(),ty:"Phase".into(),variant:variant.into()}
}

fn main() {
    let output=env::args_os().nth(1).unwrap();
    let where_=Path::new(&output);
    let mut pb=ProgramBuilder::new("defaults");
    let phase=pb.add_enum("sample","Phase", &["Zulu","Alpha","Middle"]);
    let refined=pb.add_refine("sample","Positive",Ty::Int(IntTy::U64),
        Spec::new(SpecKind::Bool(false),Ty::Bool,Span::DUMMY));
    let inner=pb.add_struct("sample","Inner",&[
        ("word",Ty::Refined(refined)),("flag",Ty::Bool),("phase",Ty::Enum(phase)),
        ("bytes",Ty::Array(Box::new(Ty::Int(IntTy::U8)),7))],false);
    pb.add_struct("sample","Nested",&[("right",Ty::Struct(inner)),("left",Ty::Struct(inner))],false);
    pb.add_struct("sample","Empty",&[],true);
    let p=pb.finish();
    let obs=ukehi::enumerate(&p).expect("validated type fixture");
    fs::write(where_.join("Definitions.lean"),ukehi::emit(&p,&obs).unwrap().defs).unwrap();
    let definitions=DefinitionBodies::from_program(&p).unwrap();
    let types=definitions.datatypes();
    assert_eq!(types.variants(&named("Phase")).unwrap(),["Zulu","Alpha","Middle"]);
    let integer=Carrier::Int;
    let byte_list=Carrier::List(Box::new(integer.clone()));
    let inner_ty=named("Inner");
    let nested_ty=named("Nested");
    assert_eq!(types.fields(&inner_ty).unwrap(),[
        ("f_word".into(),integer.clone()),("f_flag".into(),Carrier::Bool),
        ("f_phase".into(),named("Phase")),("f_bytes".into(),byte_list.clone())]);
    let inner=Term::StructLit(inner_ty.clone(),vec![
        ("f_word".into(),int(0)),("f_flag".into(),Term::BFalse),
        ("f_phase".into(),ctor("Zulu")),("f_bytes".into(),Term::ListLit(integer.clone(),vec![]))]);
    let nested=Term::StructLit(nested_ty.clone(),vec![("f_right".into(),inner.clone()),("f_left".into(),inner.clone())]);
    let cases=vec![
        (Carrier::Unit,Term::Unit),(integer.clone(),int(0)),(Carrier::Bool,Term::BFalse),
        (byte_list.clone(),Term::ListLit(integer.clone(),vec![])),
        (Carrier::Option(Box::new(nested_ty.clone())),Term::NoneLit(nested_ty.clone())),
        (named("Phase"),ctor("Zulu")),(inner_ty,inner),(nested_ty,nested),
        (named("Empty"),Term::StructLit(named("Empty"),vec![])),
    ];
    let mut checks=String::from("import Definitions\nimport audit.NativeProof.CarrierDefaults\n");
    for (index,(carrier,wanted)) in cases.into_iter().enumerate() {
        let original=seq_get(Term::ListLit(carrier,vec![]),int(-1));
        let mut claim=Goal {binders:vec![],hyps:vec![],claim:eq(original.clone(),wanted.clone())};
        definitions.compute(&mut claim);
        assert!(matches!(claim.claim,Term::True),"ground did not produce the expected value for case {index}: {:?}",claim.claim);
        checks.push_str(&format!("theorem witness{index} : {} = {} := rfl\n",
            term_text(&original).unwrap(),term_text(&wanted).unwrap()));
    }
    checks.push_str("theorem firstVariant : (default : MakotoPkg.m_sample.T_Phase) = .v_Zulu := rfl\n");
    checks.push_str("theorem nestedProjection : (default : MakotoPkg.m_sample.T_Nested).f_right.f_phase = .v_Zulu := rfl\n");
    checks.push_str("theorem optionAbsent : ∃ x : MakotoPkg.m_sample.T_Nested, (none : Option MakotoPkg.m_sample.T_Nested) ≠ some x := ⟨default, by simp⟩\n");
    fs::write(where_.join("Instantiated.lean"),checks).unwrap();
    let mut bad=ProgramBuilder::new("illtyped");
    bad.add_enum("sample","Void",&[]);
    assert!(ukehi::enumerate(&bad.finish()).is_err());
    services(where_);
    unsupported_recursion();
}

fn link(target: Ty) -> Ty { Ty::Option(Box::new(Ty::Box(Box::new(target)))) }

// Heap indirection makes these schemas legal in Core. The rules-2 declaration
// takes one or two optional links, and a refined link only without another one.
fn unsupported_recursion() {
    for shape in 0..3 {
        let mut pb = ProgramBuilder::new("unsupported");
        let id = TypeId(pb.program().types.len() as u32);
        let own = Ty::Struct(id);
        let fields = match shape {
            0 => vec![("next", Ty::Box(Box::new(own.clone())))],
            1 => vec![("a", link(own.clone())), ("b", link(own.clone())), ("c", link(own.clone()))],
            _ => vec![("left", link(own.clone())), ("right", link(Ty::Refined(TypeId(id.0 + 1))))],
        };
        assert_eq!(pb.add_struct("sample", "Node", &fields, false), id);
        pb.add_refine("sample", "Checked", own, Spec::new(SpecKind::Bool(true), Ty::Bool, Span::DUMMY));
        let program = pb.finish();
        makoto_validate::validate_partial(&program).expect("legal indirect recursion in Core");
        let errors = ukehi::enumerate_with(&program, ukehi::Rules::V2)
            .and_then(|obs| ukehi::emit(&program, &obs))
            .err().expect("unsupported recursion reached the declaration output");
        assert!(errors.iter().any(|d| d.code == ukehi::names::U_SHAPE), "{errors:?}");
    }
}

// Keep the rules-1 fixture isolated so a rules-2-only carrier cannot enter its
// declarations. Check every service field both in the type table and in the
// ground value produced by an actual failed list read.
fn services(output: &Path) {
    let mut pb = ProgramBuilder::new("services");
    let word = Ty::Int(IntTy::U128);
    let vector = Ty::Vec(Box::new(word.clone()));
    let buffer = pb.add_struct("sample", "Buffer", &[
        ("entries", vector.clone()),
        ("backup", Ty::Box(Box::new(vector.clone()))),
        ("enabled", Ty::Shared(Box::new(Ty::Bool))),
        ("counter", Ty::Atomic(Box::new(Ty::Int(IntTy::U64)))),
        ("lock", Ty::Mutex(Box::new(Ty::Bool))),
        ("total", Ty::BigInt),
        ("count", Ty::BigUint),
    ], false);
    pb.add_payload_enum("sample", "Message", &[
        ("Start", vec![Ty::Struct(buffer), word]),
        ("Done", vec![]),
    ]);
    pb.add_struct("sample", "Pair", &[("0", Ty::Bool), ("1", vector)], false);
    // A recursive link between two ordinary fields. Check the concrete
    // carrier independently of the finite, dependency-ordered shape model.
    let node = TypeId(pb.program().types.len() as u32);
    assert_eq!(pb.add_struct("sample", "Node", &[
        ("word", Ty::Int(IntTy::U8)), ("tail", link(Ty::Struct(node))), ("flag", Ty::Bool),
    ], false), node);
    let tree = TypeId(pb.program().types.len() as u32);
    assert_eq!(pb.add_struct("sample", "Tree", &[
        ("left", link(Ty::Struct(tree))), ("size", Ty::BigUint), ("right", link(Ty::Struct(tree))),
    ], false), tree);
    let p = pb.finish();
    assert!(ukehi::enumerate(&p).is_err());
    let obs = ukehi::enumerate_with(&p, ukehi::Rules::V2).expect("validated service declarations");
    let emitted = ukehi::emit(&p, &obs).unwrap().defs;
    fs::write(output.join("Services.lean"), emitted).unwrap();
    let defs = DefinitionBodies::from_program(&p).unwrap();
    let types = defs.datatypes();
    let vec_ty = Carrier::Vector(Box::new(Carrier::Int));
    let empty = Term::StructLit(vec_ty.clone(), vec![
        ("elems".into(), Term::ListLit(Carrier::Int, vec![])),
        ("cap".into(), int(0)),
    ]);
    let fields = vec![
        ("f_entries".into(), vec_ty.clone()),
        ("f_backup".into(), vec_ty.clone()),
        ("f_enabled".into(), Carrier::Bool),
        ("f_counter".into(), Carrier::Unit),
        ("f_lock".into(), Carrier::Unit),
        ("f_total".into(), Carrier::Int),
        ("f_count".into(), Carrier::Int),
    ];
    assert_eq!(types.fields(&named("Buffer")).unwrap(), fields);
    assert_eq!(types.fields(&named("Pair")).unwrap(), [
        ("f_0".into(),Carrier::Bool), ("f_1".into(),vec_ty.clone())]);
    assert_eq!(types.fields(&named("Node")).unwrap(), [
        ("f_word".into(), Carrier::Int),
        ("f_tail".into(), Carrier::Option(Box::new(named("Node")))),
        ("f_flag".into(), Carrier::Bool),
    ]);
    assert_eq!(types.fields(&named("Tree")).unwrap(), [
        ("f_left".into(), Carrier::Option(Box::new(named("Tree")))),
        ("f_size".into(), Carrier::Int),
        ("f_right".into(), Carrier::Option(Box::new(named("Tree")))),
    ]);
    // A payload enum cannot enter the ground evaluator's fieldless enum path.
    assert!(types.variants(&named("Message")).is_none());
    let mut witnesses = String::from("import Services\n");
    let default_buffer = Term::StructLit(named("Buffer"), vec![
        ("f_entries".into(), empty.clone()),
        ("f_backup".into(), empty.clone()),
        ("f_enabled".into(), Term::BFalse),
        ("f_counter".into(), Term::Unit),
        ("f_lock".into(), Term::Unit),
        ("f_total".into(), int(0)),
        ("f_count".into(), int(0)),
    ]);
    let default_pair = Term::StructLit(named("Pair"), vec![
        ("f_0".into(), Term::BFalse),
        ("f_1".into(), empty.clone()),
    ]);
    let default_node = Term::StructLit(named("Node"), vec![
        ("f_word".into(), int(0)),
        ("f_tail".into(), Term::NoneLit(named("Node"))),
        ("f_flag".into(), Term::BFalse),
    ]);
    let default_tree = Term::StructLit(named("Tree"), vec![
        ("f_left".into(), Term::NoneLit(named("Tree"))),
        ("f_size".into(), int(0)),
        ("f_right".into(), Term::NoneLit(named("Tree"))),
    ]);
    for (index, (carrier, wanted)) in [
        (vec_ty.clone(), empty),
        (Carrier::Option(Box::new(vec_ty.clone())), Term::NoneLit(vec_ty)),
        (named("Buffer"), default_buffer),
        (named("Pair"), default_pair),
        (named("Node"), default_node),
        (named("Tree"), default_tree),
    ].into_iter().enumerate() {
        let original = seq_get(Term::ListLit(carrier, vec![]), int(1));
        let mut goal = Goal {binders:vec![], hyps:vec![], claim:eq(original.clone(), wanted.clone())};
        defs.compute(&mut goal);
        // Vector literals are reified records, not named datatype records.
        // When the evaluator stops at equality, check the entire reduced term
        // against the independently specified default before invoking Lean.
        let expected = if matches!(index, 1 | 4 | 5) { Term::True } else { eq(wanted.clone(), wanted.clone()) };
        assert_eq!(goal.claim, expected, "service case {index}");
        witnesses.push_str(&format!("theorem service{index} : {} = {} := rfl\n",
            term_text(&original).unwrap(), term_text(&wanted).unwrap()));
    }
    // The native checker unfolds a recursive predicate with this term. It is
    // built separately from the match in the emitted definition.
    for (name, helper) in [("Node", "MakotoPkg.m_sample.wf_Node"), ("Tree", "MakotoPkg.m_sample.wf_Tree")] {
        let (id, carrier, body) = types.recursive_guard(helper).unwrap();
        assert_eq!(*carrier, named(name));
        let x = Bv { id, spelling: Spelling::Fixed("record".into()) };
        let claim = eq(app1(helper, x.var()), body.clone());
        let all = Term::Forall(x, carrier.clone(), Box::new(claim));
        witnesses.push_str(&format!("def guard{name} : Prop := {}\n", term_text(&all).unwrap()));
    }
    fs::write(output.join("ServiceCheck.lean"), witnesses).unwrap();
}
