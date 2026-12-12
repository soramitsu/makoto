//! Projections of Ukehi's closed vector literals in examples. These are
//! structures, never allocations or arbitrary vector variables. The literal
//! capacity must be exactly the list length (render.rs, A1 §11.1).
use ukehi::term::{int, Carrier, Term};

pub(super) fn normalize(t: &Term) -> Option<Term> {
    let (base, field) = match t {
        Term::Proj(v, field) => (v.as_ref(), field.as_str()),
        Term::App(f, args) => match (f.as_ref(), args.as_slice()) {
            (Term::Const("Makoto.V2.cap"), [v]) => (v, "cap"),
            _ => return None,
        },
        _ => return None,
    };
    let Term::StructLit(Carrier::Vector(element), fields) = base else {
        return None;
    };
    let [(first, list), (second, cap)] = fields.as_slice() else {
        return None;
    };
    let Term::ListLit(ty, values) = list else {
        return None;
    };
    if first != "elems" || second != "cap" || element.as_ref() != ty || *cap != int(values.len()) {
        return None;
    }
    if !values.iter().all(|x| {
        matches!(
            (ty, x),
            (Carrier::Int, Term::Int(_))
                | (Carrier::Bool, Term::BTrue | Term::BFalse)
                | (Carrier::Unit, Term::Unit)
        )
    }) {
        return None;
    }
    match field {
        "elems" => Some(list.clone()),
        "cap" => Some(cap.clone()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ukehi::term::{app1, Bv};

    fn literal(ty: Carrier, values: Vec<Term>, cap: usize) -> Term {
        Term::StructLit(
            Carrier::Vector(Box::new(Carrier::Int)),
            vec![
                ("elems".into(), Term::ListLit(ty, values)),
                ("cap".into(), int(cap)),
            ],
        )
    }

    #[test]
    fn closed_vector_views_require_a_well_formed_literal() {
        let elems = |v| Term::Proj(Box::new(v), "elems".into());
        for values in [vec![], vec![int(1)], vec![int(65), int(0)]] {
            let n = values.len();
            let v = literal(Carrier::Int, values.clone(), n);
            assert_eq!(
                normalize(&elems(v.clone())),
                Some(Term::ListLit(Carrier::Int, values))
            );
            assert_eq!(normalize(&app1("Makoto.V2.cap", v)), Some(int(n)));
        }
        let mut reversed = literal(Carrier::Int, vec![], 0);
        let Term::StructLit(_, fields) = &mut reversed else {
            unreachable!()
        };
        fields.reverse();
        for v in [
            literal(Carrier::Bool, vec![], 0),
            literal(Carrier::Int, vec![Term::BFalse], 1),
            literal(Carrier::Int, vec![int(1)], 0),
            literal(Carrier::Int, vec![Bv::new("x").var()], 1),
            reversed,
            Bv::new("xs").var(),
        ] {
            assert_eq!(normalize(&elems(v.clone())), None);
            assert_eq!(normalize(&app1("Makoto.V2.cap", v)), None);
        }
    }
}
