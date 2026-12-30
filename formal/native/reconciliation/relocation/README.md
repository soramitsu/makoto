# Relocation and the shared counter

Run the portable comparison with a current Kamotsu, jq and gzip. If
supplying a compiled relocation reader as the first argument, set
`HANDLER_CHECKS` to the corresponding independent reader to reuse it.

```sh
d=formal/native/reconciliation
sh "$d/relocation/test.sh"
sh "$d/isa_checks/controls.sh" relocated "$Z3" "$work/tools" "$work/engine"
sh "$d/isa_checks/relocated.sh" "$Z3" "$work/tools" "$work/engine" "$sail" "$image" \
    "$work/run/counter-proof" "$work/slide" "$LEAN_BIN" --mutations
```

The last two commands need the tools and the engine of
[isa_checks](../isa_checks/README.md).
For fresh certificates supply `--cadical "$LEAN_BIN/cadical"` and a
new proof directory. Use a new output directory for each Lean run.

* [sites.mkt](src/sites.mkt) checks six regions against the image and
  renders the Lean site list from independent disassembler observations.
  The [second decoder](../handler_checks/src/table.mkt) extracts every
  row directly from instruction bits, then checks the module digest.
* [counter.mkt](src/counter.mkt) specifies the two paths, the old-value
  boundaries, six instruction edits and one SLEIGH addend edit. It
  checks the decoded Sail fields and binds the expected Lean modules.
  The [runtime observer](../runtime_analysis/README.md) evaluates the
  symbolic register and memory state.
* [reports.mkt](src/reports.mkt) binds the image, batch, handler,
  sliding layout, solver observations and certificate. It compares
  the extension with the private prefix before updating the summary.

The fixture uses the sparse caller, original handler and twenty
counter words. Its **modeled batch** has 917 fallthroughs, 49 conditional
branches, 22 jumps and one return. The 1,468 rows agree with the
independent decoder. The resulting module must fail the historical
digest check. The generated module, header observations and summary
fixture exercise the readers without establishing the original
linked-image release. The counter certificate checks sequential effects
through the first shared increment. It supplies no concurrency proof.
