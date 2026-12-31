# Checked Norito replay

Build Kamotsu from the checkout for the machine readers and set
`KAMOTSU` to its absolute path. Keep the compiler and source verifier
matching the signed package in `libraries/norito` separate.

```sh
sh formal/native/norito.sh build --compiler "$compiler" --out "$work/rebuild" \
    --ofuda "$ofuda" --artifact "$artifact"
sh formal/native/norito.sh verify --compiler "$compiler" --kamotsu "$verifier" \
    --ofuda "$ofuda" --artifact "$artifact" --image "$work/rebuild/library.dylib" \
    --require-entries --out "$work/verified"
sh formal/native/checked_replay/test.sh
```

The [host adapter](../norito.sh) takes a private copy of the candidate,
certificate, canonical Core and adjacent evidence. It invokes the
[linker](../linked_library/), compares the exact library and calls the
matching source verifier. Use `--policy FILE --reviews DIR` together to
pass detached verification inputs to Kamotsu.

The [driver](src/main.mkt) validates the options and prepares the proof
groups in observer order for the [inventory checker](../inventory/).
It projects the public, test and intrinsic flags from Core and gets the
unique text symbol names from the linked image index. The
[checked workers](../checked_workers/) replay the linked proof modules
and check their dependencies. Python still supplies the independent
symbolic execution for the scalar, closed fixture and timed frame
proofs. The driver verifies
the source manifest before publishing, rechecks the certificate, Core
and optional timing log in the new archive, and applies the requested
coverage gates. A failed completion gate retains the report explaining
the open work.

The portable test exercises this interface on small observations. It
checks duplicate symbols across sections, an intrinsic, empty proof
groups, changed archives and the separate entry and whole-package
gates. It needs neither Apple tools nor a signed release. See the
[Darwin workflow](../README.md) for benchmark and proof replay options.
