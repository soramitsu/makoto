# Prepared String adapter

Run the standalone controls with a Kamotsu built from the checkout.

```sh
sh formal/native/release/prepared_adapter/test.sh
```

For the full Darwin ARM64 check use the
[benchmark reproduction commands](../../../../examples/norito/benchmark/typed.md#prepared-string-entry-points-on-darwin-arm64).
Set `KAMOTSU` to the checkout's compiler driver to build the observers.
Pass the signed release's matching source verifier as `--kamotsu`, its
emitter as `--compiler`, and the package's canonical artifact as `--core`.
Supply both `--policy` and `--reviews` when the source verifier requires
detached approvals. Use `--image FILE` to require an exact relink.

The [checker](src/main.mkt) validates the source replay and Core bytes,
derives the consumer manifest from the library's toolchain declaration,
and selects the C adapter's struct and function indices by name. The
[build script](../prepared_library.sh) compiles the same benchmark source
and [C bridge](bridge.c.in) as the independent benchmark implementation.
Both consumer emissions must replay the same positive number of
`makoto-linear/3` obligations and identify the emitted Core. A newer
profile requires separate qualification.

The script compares the export trie and text addresses, verifies the
signature and loads all three exports in a new process. The
[encoder proof engines](../encoder/README.md) independently bind the
consumer to the library and check the machine paths. The final receipt
compares both image identities to the rebuilt library before publishing
`prepared-library.json`. The standalone tests use a small synthetic
source receipt, compiler log and address table. They exercise the
bindings independently of the archived proofs.
