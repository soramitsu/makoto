# Prepared encoder proof archives

The [checker](src/main.mkt) binds each encoder receipt to the same
linked image, signed Core and upstream proof files. The assignment
check also binds both theorem endpoints to their compiled sources and
compares the prepared frame proof with the current Lean template.

The [Lean host](../frame_success_imports.py) replays the reflected SAT
proofs, loads each import closure and asks the checker to merge their
identities in search order. A shared module must have identical source
and object hashes. The host copies the first matching files, compiles
the theorem and controls, and compares the objects Lean actually
resolved with the checker’s selection from the verified inputs.

Run the local receipt and import controls with a Kamotsu built from
this checkout.

```sh
sh formal/native/release/entry_archive/test.sh
```

For a full replay, use the signed archives and commands in the
[native suite](../../README.md). Run [prepared_frame.sh](../prepared_frame.sh)
before [prepared_assign.sh](../prepared_assign.sh). The latter uses the
resulting `prepared-frame.json` and the same frame imports.
