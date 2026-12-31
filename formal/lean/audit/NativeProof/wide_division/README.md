# Wide division emitter audit

From the repository root, run

```sh
bash formal/lean/audit/NativeProof/wide_division.sh --mutations
```

The driver runs the compiler front end and the C emitter of this checkout.
It emits sixteen complete C units covering checked and release builds of signed and unsigned 128-bit probes
with division, remainder, both or neither. The driver never executes this C.
`MAKOTOC` and `CORE_EMIT_C` select prebuilt programs. Otherwise
[tools.sh](../production/tools.sh) builds them with `MAKOTO_SEED`.
Set `KAMOTSU` to a compiler carrying this checkout's standard library or
`WIDE_DIVISION` to a prebuilt reader. Use `--lean-bin PATH` to select the
directory containing the pinned Lean executable.

The [reference](src/reference.mkt) supplies the same widths, normalization
steps and correction count to the C and Lean templates. It reconstructs
each selected arithmetic route and the full caller, including fault
conditions, site numbers, octal diagnostic bytes and exit status.
[units.mkt](src/units.mkt) compares the complete normalized statements
with the observer output. Only the common includes, platform assertions
and entry wrapper are checked by digest. Fifty altered units must fail
at the intended helper or caller comparison.

The driver appends definitional equalities and theorem applications to
[WideDivision.lean](../../WideDivision.lean) and checks the combined file
with warnings treated as errors. C semantics, the C compiler and the
correspondence between C statements and model equations remain trusted.
