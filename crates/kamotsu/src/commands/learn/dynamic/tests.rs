use super::*;
use makoto_front::{check_linked_package_as, LanguageProfile, Options};
use makoto_interp::{Interpreter, Outcome};

// Compare every feature with independently executed Makoto, including
// reductions that the example teachers' affine readouts happen to omit.
fn round_trip(encoding: Encoding, params: &str, names: &[&str]) {
    let n = encoding.names.len();
    let (statements, expressions) = (encoding.emitter)(names, "learn", &vec![true; n], false);
    let source = format!(
        "fn teacher({params}) -> [i64; {n}] {{ [{}] }}
         fn features({params}) -> [i64; {n}] {{ {statements} [{}] }}
         fn main() {{}}",
        vec!["0i64"; n].join(","),
        expressions.join(",")
    );
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", source.as_bytes())],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    let id = FnId(
        p.fns
            .iter()
            .position(|f| f.name.name == "features")
            .unwrap() as u32,
    );
    let interpreter = Interpreter::new(&p).unwrap();
    for (args, row) in encoding.arguments.iter().zip(&encoding.rows) {
        let run = interpreter
            .run_function(id, args, &[], &mut std::io::sink())
            .unwrap();
        assert!(run.contracts_ok(), "{run:?}");
        assert_eq!(
            run.outcome,
            Outcome::Returned(Value::Array(
                row.iter()
                    .map(|x| Value::int((*x).into(), IntTy::I64))
                    .collect()
            ))
        );
    }
}

#[test]
fn sequence_reductions_match_for_empty_signed_boolean_and_wide_elements() {
    for (ty, sig) in [
        (Scalar::Int(IntTy::I16), "xs: &[i16]"),
        (Scalar::Int(IntTy::I8), "xs: &Vec<i8>"),
        (Scalar::Bool, "xs: &[bool]"),
        (Scalar::Int(IntTy::U32), "xs: &[u32]"),
    ] {
        let data = sequence::load(
            &Sampling::Generated(24),
            ty,
            sig.contains("Vec"),
            "teacher".into(),
            true,
        )
        .unwrap();
        let n = if sig.ends_with("u32]") { 15 } else { 16 };
        assert_eq!(data.rows[0], vec![0; n]);
        assert_eq!(data.rows[1][3], ty.bounds().min);
        assert_eq!(data.rows[2][4], ty.bounds().max);
        round_trip(data, sig, &["xs"]);
    }
}

#[test]
fn graph_reductions_match_in_both_directions() {
    for (ty, sig) in [
        (Scalar::Int(IntTy::I8), "i8"),
        (Scalar::Bool, "bool"),
        (Scalar::Int(IntTy::I32), "i32"),
    ] {
        let data = graph::load(&Sampling::Generated(32), ty, "teacher".into()).unwrap();
        assert_eq!(data.rows[0].len(), if sig == "i32" { 6 } else { 8 });
        round_trip(
            data,
            &format!("xs: &[{sig}], src: &[u32], dst: &[u32], root: u32"),
            &["xs", "src", "dst", "root"],
        );
    }
}
