//! Compare the validator's treatment of nested owning places with the
//! field model. Bits 0, 1 and 2 select pair.left, pair.right and tail.
use makoto_core::{Block, IntTy, ParamMode, Rvalue, Ty};
use makoto_validate::build::*;
use makoto_validate::validate_partial;

fn probe(refill: bool, yes: u8, no: u8, after: u8) -> bool {
    let mut b = ProgramBuilder::new("drop_matrix");
    let bytes = Ty::Vec(Box::new(Ty::Int(IntTy::U8)));
    let pair = Ty::Struct(b.add_struct(
        "main",
        "Pair",
        &[("left", bytes.clone()), ("right", bytes.clone())],
        false,
    ));
    let mut fields = vec![("pair", pair.clone()), ("tail", bytes.clone())];
    if refill {
        // A projected assignment needs a live root, even when all three
        // owned leaves have already been dropped.
        fields.push(("tag", Ty::Bool));
    }
    let root = Ty::Struct(b.add_struct("main", "Outer", &fields, false));
    let mut f = FnBuilder::new("main", "check", Ty::Unit);
    let mode = if refill {
        ParamMode::RefMut
    } else {
        ParamMode::Value
    };
    let x = f.param("x", root, mode);
    let split = f.param("split", Ty::Bool, ParamMode::Value);
    let places = [
        pl_field(x, &[0, 0]),
        pl_field(x, &[0, 1]),
        pl_field(x, &[1]),
    ];
    let drops = |mask: u8| -> Block {
        places
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, place)| drop_(place.clone()))
            .collect()
    };
    let mut body = vec![if_(copy(split), drops(yes), drops(no))];
    if refill {
        // Normalisation folds two definite child holes into one parent.
        if after & 3 == 3 {
            let replacement = f.param("pair", pair, ParamMode::Value);
            body.push(assign(pl_field(x, &[0]), mov(replacement)));
        }
        for (i, place) in places.iter().enumerate() {
            if after & (1 << i) != 0 && !(i < 2 && after & 3 == 3) {
                let name = ["left", "right", "tail"][i];
                let replacement = f.param(name, bytes.clone(), ParamMode::Value);
                body.push(assign(place.clone(), mov(replacement)));
            }
        }
    } else {
        body.extend(drops(after));
    }
    body.push(ret_unit());
    b.add_fn(f.finish(body));
    match validate_partial(&b.finish()) {
        Ok(()) => true,
        Err(errors) => {
            let projected = refill && (yes & 3 == 3 || no & 3 == 3) && matches!(after & 3, 1 | 2);
            assert!(
                errors.iter().any(|d| d.code == "E0923")
                    && errors
                        .iter()
                        .all(|d| matches!(d.code.as_str(), "E0923" | "E0904"))
                    && errors.iter().any(|d| d.code == "E0904") == projected,
                "unexpected diagnostic for {refill} {yes} {no} {after}: {errors:?}"
            );
            false
        }
    }
}

// Shapes 0 and 5 consume an owned input. Shapes 1..4 restore a
// mutable borrow. A sibling tag keeps the enclosing root available.
fn linear(shape: u8, yes: u8, no: u8, last: u8) -> bool {
    let mut b = ProgramBuilder::new("linear_matrix");
    let bytes = Ty::Vec(Box::new(Ty::Int(IntTy::U8)));
    let mut fields = vec![("bytes", bytes.clone())];
    if shape == 2 {
        fields.push(("tag", Ty::Bool));
    }
    let ticket = Ty::Struct(b.add_struct_02("main", "Ticket", &fields, false, true, None));
    let root = if shape < 3 {
        ticket.clone()
    } else {
        let mut fields = vec![("ticket", ticket.clone())];
        if shape == 4 {
            fields.push(("tag", Ty::Bool));
        }
        Ty::Struct(b.add_struct("main", "Envelope", &fields, false))
    };
    let forward = shape == 5 && last == 1;
    let ty = if forward { root.clone() } else { Ty::Unit };
    let mut f = FnBuilder::new("main", "check", ty);
    let mode = if matches!(shape, 0 | 5) {
        ParamMode::Value
    } else {
        ParamMode::RefMut
    };
    let x = f.param("x", root.clone(), mode);
    let split = f.param("split", Ty::Bool, ParamMode::Value);
    let field = pl_field(x, if shape < 3 { &[0] } else { &[0, 0] });
    let mut arm = |action: u8| -> Block {
        match action {
            0 => vec![],
            1 => vec![drop_(field.clone())],
            2 => {
                let value = f.temp(bytes.clone());
                vec![let_(value, Rvalue::Unpack(mov(x))), drop_(pl(value))]
            }
            3 => vec![drop_(pl(x))],
            _ => unreachable!(),
        }
    };
    let mut body = vec![if_(copy(split), arm(yes), arm(no))];
    if !forward && last != 0 {
        let (dest, typ) = match last {
            1 => (field, bytes),
            2 => (pl(x), root),
            3 => (pl_field(x, &[0]), ticket),
            _ => unreachable!(),
        };
        let fresh = f.param("fresh", typ, ParamMode::Value);
        body.push(assign(dest, mov(fresh)));
    }
    body.push(if forward { ret(mov(x)) } else { ret_unit() });
    b.add_fn(f.finish(body));
    match validate_partial(&b.finish()) {
        Ok(()) => true,
        Err(errors) => {
            let unavailable =
                (yes == 1 || no == 1) && matches!((shape, last), (1 | 3 | 4 | 5, 1) | (3, 3));
            assert!(
                errors.iter().any(|d| d.code == "E0904") == unavailable
                    && errors.iter().any(|d| d.code == "E0923") != forward
                    && errors
                        .iter()
                        .all(|d| matches!(d.code.as_str(), "E0923" | "E0904")),
                "unexpected linear diagnostic for {shape} {yes} {no} {last}: {errors:?}"
            );
            false
        }
    }
}

fn main() {
    for refill in [false, true] {
        for yes in 0..8 {
            for no in 0..8 {
                for after in 0..8 {
                    let accepted = probe(refill, yes, no, after);
                    println!("{refill} {yes} {no} {after} {accepted}");
                }
            }
        }
    }
    for (shape, ends) in [1, 3, 3, 4, 4, 2].into_iter().enumerate() {
        let arms = if shape == 0 { 4 } else { 2 };
        for yes in 0..arms {
            for no in 0..arms {
                for last in 0..ends {
                    let accepted = linear(shape as u8, yes, no, last);
                    println!("linear {shape} {yes} {no} {last} {accepted}");
                }
            }
        }
    }
}
