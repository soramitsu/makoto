//! Decode only the original symbolic inputs. Never present a speculative
//! choice of a helper result or abstract loop predecessor as a concrete bug.
use super::{Bit, Checker, Value};
use crate::{LocalId, Ty};
use serde_json::{json, Value as Json};

fn decode(cx: &Checker, value: &Value, bits: &[(u32, usize, bool)]) -> Option<Json> {
    let fields = |xs: &[Value]| {
        xs.iter()
            .map(|x| decode(cx, x, bits))
            .collect::<Option<Vec<_>>>()
    };
    Some(match value {
        Value::Unit => Json::Null,
        Value::Input(LocalId(slot), ty) => {
            let start = bits.partition_point(|x| x.0 < *slot);
            let mut n = 0u128;
            for &(_, bit, _) in bits[start..].iter().take_while(|x| x.0 == *slot) {
                n |= 1u128.checked_shl(bit as u32)?;
            }
            match ty {
                Ty::Bool => json!(n != 0),
                Ty::Int(i) if i.signed() => {
                    let shift = 128 - i.bits();
                    let signed = ((n << shift) as i128) >> shift;
                    i64::try_from(signed)
                        .map(Json::from)
                        .unwrap_or_else(|_| json!(signed.to_string()))
                }
                Ty::Int(_) => u64::try_from(n)
                    .map(Json::from)
                    .unwrap_or_else(|_| json!(n.to_string())),
                _ => return None,
            }
        }
        Value::Parts(xs) => json!(fields(xs)?),
        Value::Maybe(tag, v) => {
            if cx.bdd.assigned(*tag, bits)? {
                json!({"Some":decode(cx,v.as_ref()?,bits)?})
            } else {
                json!("None")
            }
        }
        Value::Choice(xs) => {
            let (i, (_, vs)) = xs
                .iter()
                .enumerate()
                .find(|(_, x)| cx.bdd.assigned(x.0, bits) == Some(true))?;
            json!({"variant":i,"fields":fields(vs)?})
        }
        _ => return None,
    })
}

pub(super) fn values(
    cx: &Checker,
    inputs: &[Value],
    bits: &[(u32, usize, bool)],
) -> Option<Vec<Json>> {
    inputs.iter().map(|v| decode(cx, v, bits)).collect()
}

pub(super) fn explain(cx: &mut Checker, bad: Bit, inputs: &[Value]) -> String {
    let n = cx.stats.input_coordinates;
    let concrete = cx.bdd.entry_witness(bad, n);
    let label = if cx.stats.loops != 0 {
        "possible counterexample under loop abstraction"
    } else if concrete.is_some() {
        "counterexample"
    } else {
        "possible counterexample under opaque replies"
    };
    let Some(bits) = concrete.or_else(|| cx.bdd.entry_witness(bad, u32::MAX)) else {
        return String::new();
    };
    let Some(values) = values(cx, inputs, &bits) else {
        return String::new();
    };
    format!(" ({label}, inputs {})", json!(values))
}
