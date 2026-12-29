# Compiler generation records

Use the Kamotsu built from this checkout. The shell test accepts an
optional path to the built executable. Its synthetic fixtures include
both compiler profiles and three tool identities. It writes a small
C file and log, computes their digests independently, and changes the
recorded inputs, model, log and length.

```sh
d=formal/native/reconciliation
sh "$d/compiler_inputs/test.sh"
python3.12 -OB "$d/compiler_execution.py" --controls \
  --packet "$prior" --tests "$work/reads"
```

The second command uses the [compiler qualification](../runtime-reads.md)
archives. The observer checks their digests, then asks the independent
[Arm command reader](../arm_sources/src/main.mkt) for both recipes.
The [Makoto checker](src/main.mkt) builds test proposals from the
parent command, checks the selected toolchain and rejects changes to
the flags, cache state, version, release and Arm inputs.

During a build, the same checker also verifies the generation record.
It hashes the unmodified input bytes, streams the generated source
and log with `std::file_snapshot::digest`, and checks the exact
record fields before returning the model digest to the observer.

The [compiler views checker](../compiler_views/README.md) uses these
authenticated translations for the dispatch, instruction export and
complete definition comparisons. It checks the build inputs and the
continuous observations for each profile.
