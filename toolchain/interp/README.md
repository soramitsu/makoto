# Core interpreter

`core-run run FILE [options]` runs the entry point of a stored Core program,
and `core-run test FILE [options]` its tests and companion examples. Both
validate the program first. Build and check them after
[bootstrapping](../README.md#start-without-rust) with

```sh
sh toolchain/interp/check.sh target/toolchain/makoto-seed
```

The [build script](build.sh) uses the supplied seed or checked compiler
to build a private copy of the [Makoto emitter](../src/emit.mkt) with
the [line flush change](compiler.patch). The pinned seed buffers redirected
output. In `core-run`, `println()` flushes standard output and checks for
write errors. The [pipe test](check.sh) waits for [`talk`](cases/talk.core.json)
to print `first` before sending input. This exercises the same executable
build as the package driver, with default buffering.

The build needs `patch` and a C11 compiler for the host. Set `HOST_CC` to
select that compiler when cross-compiling. `CC` builds the target program.

The stored answers in [cases](cases) come from the Rust compiler and its
tests, or were worked out by hand from the specification. No answer comes
from this interpreter.

## Known differences from the Rust interpreter

- If standard output cannot be written, the program ends with status 101 and
  `Makoto runtime check failed`. The Rust interpreter ends with status 1. The
  language has no write to standard output that returns an error, and an
  operation for this case alone is not worth its cost.
- A failed read of standard input ends the same way, except for a directory.
  A directory is recognized before the run, and the first read reports it as
  the Rust interpreter does (K0507, status 1). With standard input closed,
  Windows reports a failed read (status 101). The POSIX host recognizes
  the missing descriptor before the run and supplies end of input.
- A new coverage report is readable by its owner only (mode 0600). The Rust
  tool leaves the mode to the umask.
- An existing coverage report is removed and written again. The Rust tool
  replaces it in one step, and also replaces one that it may not read.
- A world file that is a symbolic link is refused. The Rust tool follows it.

## Limits

Expressions, types and values may nest without a limit of their own. The
validator refuses blocks and proof steps that nest deeper than 600 calls of
its walk, which is far beyond the 64 levels that source text may have, and
`Map` keys that nest deeper than 8,192 levels. A proof step whose nested
`forall` binders and steps need more than 1,024 calls ends the program with
status 101.
