# Rebuild the mixed loan proof from its sources

[The host](loan_trace.py) reconstructs the inputs to the
[mixed machine](LOAN-MACHINE.md) and the [frame proof](LOAN-FRAME.md).
The [Makoto checker](loan_cases/src/cold.mkt) compares the exact union
of all seven incremental reports against
one set of Lean sources. The reports for [weights](LOAN-WEIGHTS.md),
[suspended frames](LOAN-VACANCY.md), [inner calls](LOAN-INNER.md),
[traces](LOAN-TRACE.md) and [writeback orders](LOAN-ORDER.md)
remain separate and retain their original checksums.

The machine has 401 parent modules. The 511-module frame proof shares
400 of them and introduces 111. The remaining parent is `AxiomCheck`.
Four more modules support earlier tests and conclusions outside the
frame dependency graph. They are `LoanWeightsControls`,
`LoanVacancyControls`, `LoanInnerChecked` and `LoanInnerControls`.
Together the seven reports cover **516 distinct modules**.

The cold report lists the source SHA-256 and combined Lean and
`leanchecker` output for each module. An empty list means that the two
commands finished silently. The checker stops on a nonzero exit.
It reconstructs the full 401-parent report, checks its independent
digest and compares diagnostics for all 72 extension modules named
by the individual reports. It also checks the digest of the entire
cold report. Six controls exercise changed source digests, an omitted
module, an additional module and changed parent and extension output.

For the measured run, each module was built and checked once from
source in private scratch directories. Later batches used the matching
objects from this run. The reproduction command below runs the full
set in one fresh directory. In both cases this check concerns proof
compilation and kernel replay. The per-release drivers still supply
the theorem dependency audits, VM runs and comparison with the Rust
interpreter. See their individual pages for the exact theorem hypotheses.

## Reproduction

Set `packet` to the extracted `qualification-sail-20261221` directory
and `artifacts` to the dispatch qualification's `s1` directory.
Use Kamotsu from this checkout and Python 3.12 with Lean and `leanchecker`
4.30.0 on `PATH`.
From the repository root, first compare the pinned report offline.

```sh
s1=formal/lean/audit/S1
run_cold_audit() {
  python3.12 -OBS "$s1/loan_trace.py" --stage cold --bundle "$packet/s1" \
    --dispatch "$artifacts" --controls "$@"
}
run_cold_audit --archive "$artifacts/cold"
```

To rebuild from source without importing earlier project objects,
run the following in the same shell. Add `--jobs 2` to
`run_cold_audit` to run two independent modules at a time.

```sh
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
work=$(mktemp -d)
run_cold_audit --out "$work/cold"
cmp "$work/cold/report.json" "$artifacts/cold/report.json"
```

The focused suite `sh formal/lean/audit/S1/loan_cases/check.sh`
includes seven synthetic ledgers with the original module counts. It
checks the traced audit against the historical renderer, exercises
source and diagnostic disagreements and rejects a re-sealed overlapping
extension. The synthetic tests run independently of the external packet.
