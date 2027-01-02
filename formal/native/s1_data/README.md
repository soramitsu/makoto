# S1 release and certificate checks

[Product replay](../../lean/audit/S1/product_bounds.sh) consumes either a
proof report and lock or a verified product release. [Direct certificate
replay](../../lean/audit/S1/data_cert.sh) checks releases of `steps`,
`product` and `chain`, plus the Ukehi question corpus. See the
[reproduction commands](../../lean/audit/S1/data_cert.md) for the frozen
compiler and the historical checker option.

The process adapters run the real compiler, verifier, Ukehi observer,
Lean and leanchecker. Makoto checks the inputs at each boundary.

* `compiler` reconstructs the inventory of the toolchain sources, whose digest
  is the build in locks and certificates, from the files that
  `toolchain/commands/build.sh` names. It selects evidence bytes by
  digest in obligation order and extracts the exact observed fields.
  `lockfile` reads the compiler's version-one lock via `toml_v1`.
* `archive` binds the Core, ordered goals, selector, weights, receipts
  and every direct checker invocation. Independent native readers rebuild
  statements, release identifiers, signed matrix calls and the checker
  declaration. A cache entry alone cannot establish an accepted release.
* `product` prepares the selected proof requests and checks the VM
  transcript. [s1_product](../s1_product/README.md) builds typed Lean
  declarations using checkout templates and the archived bytes.
* `cert` measures the import graph and names every theorem in source
  order. `release` reconstructs VM expectations from the original
  functions. `changes` selects proof paths and alters exactly the specified
  fields of negative fixtures. The report checker independently matches
  the source map, replay logs, controls and refusal counts.

The historical profile-3 proof names its original driver as a hashed
input. The reader takes the 158,389 bytes of the published generator
directly from Git and checks its SHA-256 and the end of the stream.
For a new corpus it hashes the Makoto generator files in order. The archived kernel
must match the audited digest chosen by the caller. The default uses
the checkout and `--historical-kernel` reads the fixed Git revision
`d049ba5e` for both the digest and its Lean checker definitions. The
kernel reader checks the 7,630-byte host and its SHA-256, then emits only
the Makoto pin for replay and the changed-kernel control. The
inventory of an older report lists the sources of the Rust compiler. Check
such a report with the driver of its own revision. A
successful archive comparison performs no Rust or Lean run.

Use a Kamotsu built from this checkout for the helper tests.
In a full clone, run `bash formal/native/s1_data/test.sh --archives` and
`bash formal/lean/audit/NativeProof/kernel_model/test.sh --archives`
to include the original Git objects. A missing object fails either check.

```sh
bash formal/native/s1_data/test.sh
bash formal/native/s1_product/test.sh
```

The tests use disposable synthetic inputs. A full certificate qualification
requires the original release sources and a report matching the published
digest.
