# Reserve and copy replay

Use the generated `process.c` from the pinned linked store. From this directory run

```sh
./check.sh byte_reserve --c DIR/process.c
./check.sh wide_reserve --c DIR/process.c --sanitize
./check.sh byte_copy --c DIR/process.c
./test.sh DIR/process.c
```

The Makoto reader extracts the emitted helpers, checks the source and model
pins, and fills the C and Rust harness templates. Its arithmetic uses 128-bit
intermediates for the complete 64-bit input range and the seven tested element
widths. Synthetic C allocations always fail. The interpreter also grants large
logical allocations to check its capacity calculation.

The shell runs the independent C and Rust code on disposable copies. It
requires ordinary exits and the expected diagnostics for all ten single-edit
programs. The byte harness checks five more edits in one invocation. The
`layout` mode is shared with the linked type inventory check. The surrounding
store audits reuse a single temporary Makoto build per process.
