// Public API replay of the two actual datatype consumers. Output is the exact
// emitted declaration module and original/reduced expressions for Lean.
use makoto_base::Span;
use makoto_core::{IntTy, Spec, SpecKind, Ty};
use makoto_validate::build::ProgramBuilder;
use std::{env,fs,path::Path};
use ukehi::term::{eq, int, seq_get, term_text, Carrier, Term};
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
}
