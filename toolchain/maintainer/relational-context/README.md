# Relational context evidence

Run the regression from the repository root.

```sh
sh toolchain/relational-context-test.sh target/toolchain/makoto-seed
```

The fixtures preserve both unprepared relational statements and their
certificates from the library-kit release with Ofuda ID
`13ebe8308fe022fd60eeabf7dd32e40647b3a838168086fe8fb8eec6953b8160`.
The original statement archive has SHA-256
`c1e3fcb69c5ebb9ef07a2acfc7233ea585a88e28725a38ae798ad57bc4eef23b`.
The statement and certificate files have no trailing line feed.

The selector first rewrites the original scalar and sequence context
and splits its top-level conjunctions. Only then does it choose up to
40 relevant premises. Both examples produce the same 32-by-24 signed
matrix. The test pins all 768 cells of each matrix, as exported by
the independent source observer with selector `relational` and
encoded in the order emitted by `branches::matrices`.

Each claim includes a character-code alternative to the range 65
through 90. Tightening either endpoint breaks the proof. Changing
the alternative from 91 to 92 leaves the range proof intact, but
the authenticated statement digest still rejects the change.
The test also checks every single coefficient edit and a positive
scaling of all weights.
