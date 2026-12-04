//! Transport a single linear contradiction to the embedded Makoto checker.
//! The host encodes signed coefficients losslessly, without summing or multiplying them.

use makoto_core::{FnId, IntTy, Program, QName};
use makoto_interp::{Interpreter, Outcome, Value};
use std::sync::OnceLock;

pub(super) const SOURCE: &[u8] = include_bytes!("kernel.mkt");
const MAX_CELLS: usize = 65_536;
// Requalify changes with formal/lean/audit/NativeProof/core_witness.py.
const AUDITED_CORE_DIGEST: &str =
    "35206dc8d79181cc94530134a50e351600455515041b3d8b0393482498aff0c8";

struct Kernel {
    interpreter: Interpreter<'static>,
    contradiction: FnId,
}

fn require_audited_core(program: &Program) -> Result<(), String> {
    let actual = program.digest().map_err(|e| e.to_string())?;
    if actual.to_hex() != AUDITED_CORE_DIGEST {
        return Err(format!(
            "embedded arithmetic checker Core {actual} differs from the audited Core sha256:{AUDITED_CORE_DIGEST}"
        ));
    }
    Ok(())
}

fn kernel() -> Result<&'static Kernel, String> {
    static PROGRAM: OnceLock<Result<Program, String>> = OnceLock::new();
    static KERNEL: OnceLock<Result<Kernel, String>> = OnceLock::new();
    KERNEL
        .get_or_init(|| {
            let program = PROGRAM
                .get_or_init(|| {
                    let files = [("src/main.mkt", SOURCE)];
                    let options = makoto_front::Options {
                        package: "native_arithmetic_kernel".into(),
                        granted: Some(Default::default()),
                    };
                    makoto_front::check_package(&files, &options)
                        .map(|output| output.program)
                        .map_err(|diagnostics| {
                            diagnostics.render(&makoto_front::source_map(&files))
                        })
                })
                .as_ref()
                .map_err(Clone::clone)?;
            require_audited_core(program)?;
            let name = QName::new("main", "contradiction");
            let index = program
                .fns
                .iter()
                .position(|f| f.name == name)
                .ok_or("embedded arithmetic checker has no contradiction function")?;
            let interpreter = Interpreter::new(program)
                .map_err(|e| e.to_string())?
                .with_contract_checking(false);
            Ok(Kernel {
                interpreter,
                contradiction: FnId(index as u32),
            })
        })
        .as_ref()
        .map_err(Clone::clone)
}

fn word(x: u64) -> Value {
    Value::Int(i128::from(x), IntTy::U64)
}

#[cfg(test)]
pub(super) fn observed_program() -> &'static Program {
    kernel()
        .expect("initialized arithmetic kernel")
        .interpreter
        .program()
}

pub(super) fn check(rows: &[Vec<i128>], weights: &[u64]) -> Result<bool, String> {
    let Some(columns) = rows.first().map(Vec::len) else {
        return Ok(false);
    };
    if columns == 0 || rows.len() != weights.len() || rows.iter().any(|row| row.len() != columns) {
        return Ok(false);
    }
    if rows.len() > MAX_CELLS / columns {
        return Err(format!(
            "native arithmetic certificate exceeds {MAX_CELLS} matrix cells"
        ));
    }
    // Omit zero-weight rows in transport. Keep every column, the signed
    // coefficients of each selected row, and its exact supplied multiplier.
    let mut cells = Vec::new();
    let mut selected_weights = Vec::new();
    for (row, &weight) in rows.iter().zip(weights) {
        if weight != 0 {
            selected_weights.push(word(weight));
            for &coefficient in row {
                let magnitude = coefficient.unsigned_abs();
                cells.push(word(u64::from(coefficient.is_negative())));
                cells.push(word(magnitude as u64));
                cells.push(word((magnitude >> 64) as u64));
            }
        }
    }
    let args = [
        Value::Array(cells),
        Value::Array(selected_weights),
        Value::Int(columns as i128, IntTy::Usize),
    ];
    let kernel = kernel()?;
    #[cfg(test)]
    super::audit::call(&args);
    let run = kernel
        .interpreter
        .run_function(kernel.contradiction, &args, &[], &mut std::io::sink())
        .map_err(|e| e.to_string())?;
    match run.outcome {
        Outcome::Returned(Value::Bool(verdict)) => Ok(verdict),
        other => Err(format!(
            "embedded arithmetic checker did not return a verdict: {other:?}"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refuses_a_well_typed_change_to_the_audited_checker() {
        let text = std::str::from_utf8(SOURCE).unwrap();
        let original = "small_negative <= small_positive";
        assert_eq!(text.matches(original).count(), 1);
        let changed = text.replace(original, "small_negative < small_positive");
        let files = [("src/main.mkt", changed.as_bytes())];
        let options = makoto_front::Options {
            package: "native_arithmetic_kernel".into(),
            granted: Some(Default::default()),
        };
        let program = makoto_front::check_package(&files, &options)
            .unwrap()
            .program;
        assert!(require_audited_core(&program)
            .unwrap_err()
            .contains("differs from the audited Core"));
        require_audited_core(observed_program()).unwrap();
    }

    #[test]
    fn requires_both_cancellation_and_a_strict_contradiction() {
        let rows = [vec![-3, 1, -2], vec![2, -1, 2]];
        assert!(check(&rows, &[1, 1]).unwrap());
        assert!(!check(&rows, &[2, 1]).unwrap());
        assert!(!check(&[vec![-2, 1, -2], rows[1].clone()], &[1, 1]).unwrap());
        assert!(!check(&rows, &[0, 0]).unwrap());
        assert!(check(&[vec![100], vec![-1]], &[0, 1]).unwrap());
    }

    #[test]
    fn checks_products_and_carries_beyond_u128_exactly() {
        let max = i128::MAX;
        let rows = [vec![i128::MIN, max], vec![max, -max]];
        assert!(check(&rows, &[u64::MAX, u64::MAX]).unwrap());
        assert!(!check(&rows, &[u64::MAX, u64::MAX - 1]).unwrap());
        let positive = vec![max, max];
        let negative = vec![-max, -max];
        let mut rows = vec![positive; 8];
        rows.extend(vec![negative; 8]);
        assert!(!check(&rows, &[u64::MAX; 16]).unwrap());
        rows[15][0] -= 1;
        assert!(check(&rows, &[u64::MAX; 16]).unwrap());
        rows[15][1] -= 1;
        assert!(!check(&rows, &[u64::MAX; 16]).unwrap());
    }

    #[test]
    fn different_wide_weights_must_cancel_in_every_limb() {
        let a = (1u64 << 40) + 37;
        let b = (1u64 << 32) + 7;
        let coefficient = (1i128 << 69) + 57;
        let mut rows = [
            vec![-1, i128::from(b) * coefficient],
            vec![0, -i128::from(a) * coefficient],
        ];
        assert!(check(&rows, &[a, b]).unwrap());
        rows[0][1] += 1 << 64;
        assert!(!check(&rows, &[a, b]).unwrap());
        let wide = 1i128 << 32;
        let mut mixed = [vec![-1, wide], vec![0, 1 - wide], vec![0, -1]];
        assert!(check(&mixed, &[65_535; 3]).unwrap());
        mixed[2][1] = -2;
        assert!(!check(&mixed, &[65_535; 3]).unwrap());
    }

    #[test]
    fn rejects_invalid_dimensions_and_bounds_resources() {
        assert!(!check(&[], &[]).unwrap());
        assert!(!check(&[vec![]], &[1]).unwrap());
        assert!(!check(&[vec![-1], vec![]], &[1, 0]).unwrap());
        assert!(!check(&[vec![-1]], &[]).unwrap());
        assert!(check(&[vec![-1; MAX_CELLS + 1]], &[1]).is_err());
    }
}
