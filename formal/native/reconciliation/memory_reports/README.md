# Memory projection reports

Run `sh formal/native/reconciliation/memory_reports/test.sh` with the
Kamotsu from this checkout. The optional first argument selects an
existing executable. The fixtures contain 48 synthetic axiom lines
across 14 modules and a transcript for twelve rejection controls.

[The Makoto checker](src/main.mkt) reads the decoded report object.
It uses `std::lean_reports::axiom_line` to parse each line, accepts
the three allowed dependencies, checks the namespace, and requires
the named theorems in all nine groups. Unexpected output fails the
run. The production caller checks the report digest separately.

For the [archived run](../memory-calls.md), the `plan` command gives
[the native archive reader](../memory_archive/README.md) three program changes and two
theorem edits. The observer also exercises byte changes, the module
closure and local cache, and missing or noisy reports. The `controls`
command checks the twelve rejection reasons in order. This run
requires the prior correspondence directory and memory extension.
It checks the archive without invoking Lean or authenticating the
provenance of cached objects.
