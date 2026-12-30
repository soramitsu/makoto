# Prepared encoder proof archives

The [checker](src/main.mkt) binds each encoder receipt to the same
linked image, signed Core and upstream proof files. The assignment
check also binds both theorem endpoints to their compiled sources and
compares the prepared frame proof with the current Lean template.

The [driver](compose.sh) checks the original and downstream search paths
through the [module reader](../module_identity/resolve.sh). The checker
binds the exact receipt bytes, checks the frame theorem, and verifies
that every module containing a reflected assertion has its recorded
DIMACS and LRAT files. [Frame qualification](../frame_success_imports.sh)
rebuilds each module in the signed closure. The [publication checks](src/publication.mkt)
compare the regenerated Lean sources and the frame inputs with the
archived receipts. For each reflected assertion, Lean regenerates the
DIMACS input and replays the retained LRAT proof. The independent RUP
checker reads the regenerated problem and proof as well.

The [import driver](imports.sh) uses
the checker's ordered module selection to copy verified objects and
their sources. It compiles the theorem and controls, then checks
the actual transitive imports and rejects a substituted object before
publishing the new receipt.

Run the local receipt and import controls with a Kamotsu built from
this checkout.

```sh
sh formal/native/release/entry_archive/test.sh
```

For a full replay, use the signed archives and commands in the
[native suite](../../README.md). Run [prepared_frame.sh](../prepared_frame.sh)
before [prepared_assign.sh](../prepared_assign.sh). The latter uses the
resulting `prepared-frame.json` and the same frame imports.
