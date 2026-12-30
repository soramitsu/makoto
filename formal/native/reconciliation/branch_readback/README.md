# Branch token readback

Use Kamotsu built from this checkout. The first command needs only the
native compiler. The second uses the [ARM model environment](../regenerated-sail.md).

```sh
d=formal/native/reconciliation
sh "$d/branch_readback/test.sh"
"$py" -OB "$d/regenerated_tokens.py" --controls
```

For the complete run, set `MAKOTO_TEST_SAIL_C` to the regenerated
`armv9.c` and `MAKOTO_TEST_REGENERATED` to the replay directory. Each
variable independently enables its corresponding checks.

The [Makoto reader](src/main.mkt) locates the two assignments in each Sail
and C revision, tokenizes them, reads the generated label numbers, and
emits `BranchObservations.lean`. It restricts token spelling before printing
a Lean string, checks each label and verifies both 64-row route tables.
The independent Lean grammars check the emitted data when the replay
compiles the module.

```sh
branch_routes new v8_base.sail stubs.sail fetch.sail >inputs.json
branch_readback source inputs.json
branch_readback generated hint.c fetch.c
```

`source` prints the tokens of `Hint_Branch` and of the reset branch in the
instruction fetch. `generated` takes the emitted C of `Hint_Branch` and of
the function that holds the reset. It prints the same two token lists and
the ten label and variable numbers. A missing or repeated region is refused.

The portable fixture contains tokens from both pinned Sail revisions.
It reuses the older C snapshot for both C slots and uses illustrative
route tables. The saved digest checks all 9,236 witness bytes against the
original renderer. The fixture also exercises the three observation
formats with synthetic responses.

In the ARM model environment the reader supplies probes and checks host
observations of the recorder, renamings, statement parser and 35 changed
inputs. With the generated C file it also checks six dispatch groups and
34 grammar and storage refusals. With a replay directory it checks 56
reports, the regenerated text of four Lean modules, the source bindings
and 60 edits. These checks do not rebuild or reverify the replay archive.
