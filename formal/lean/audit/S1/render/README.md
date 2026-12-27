# S1 observations and counterexamples

The [audit host](../production.py) invokes the Rust Core observer and checks
its identities before asking either Makoto program to emit Lean. The host
also runs the compiler against changed sources and checks the release and
verifier results when requested. The [Lean check](../check.py) elaborates
the completed files and runs the kernel checker.

## Reproduce a case plan

From this directory, build into a disposable folder with a current Kamotsu.

```sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
./build.sh "$tmp"
"$tmp/target/debug/s1_render" --plan fixtures/SignedSlice.json
./test.sh
./matrix/test.sh
```

The [fixtures](fixtures) give the digest, edit sites, expected changed
positions and concrete witnesses for each family. Row and premise positions
in fixtures are one-based. The generated Lean lookup uses zero-based
indices. Ordinary flow witnesses use the complete binder order, including
placeholders. Multi-site witnesses supply a map of binder names to values.
Every key must occur in the observed row. Names ending in `_p` and `_q`
select the two declared root sizes.

For the signed fixtures the same decimal tokens supply the source and
Lean bounds. Some of the expected mathematical results exceed the machine
range. A source edit can open multiple obligations, each with its own
witness. A null slice witness selects the helper's independent write check.
The [decoder edits](../inputs/controls/rules) start from observed bytes
and apply each change to a fresh copy.

## What the two programs check

* [s1_render](src/main.mkt) checks source edit multiplicity, expands
  signed arguments, selects premises by index, and renders the original
  bytes, projected terms and samples through [templates](templates).
  The heap checks compare the complete canonical inventory digest before
  emitting any of its statements. A missing-contract diagnostic must match
  its operation, code and first caller.
* [s1_matrix](matrix/src/main.mkt) checks unchanged obligation identities,
  classes, binder names and carriers, the exact ordered list of changed
  digests, and a changed Core identity. It emits both the three-argument
  source programs and the Lean legality examples. It also checks the exact
  sequence of Rust drop decisions before the host publishes the Lean file.
  To include all 1,104 decisions in the focused regression test, pass
  `./matrix/test.sh` the path of a compiled [observer](../drop_matrix.rs).

The renderer accepts the template directory and a JSON request, followed
when needed by separate files for raw Core, the independent Core tree,
the projected inventory, the failing row and the expected shape. Rejection
can happen after the first fields have been emitted. The host captures
each command's output and discards it on any nonzero status.
