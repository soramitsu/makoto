# Reserve and copy replay

Use the generated `process.c` from the pinned linked store. From this directory run

```sh
./check.sh byte_reserve --c DIR/process.c
./check.sh wide_reserve --c DIR/process.c --sanitize
./check.sh byte_copy --c DIR/process.c
./test.sh DIR/process.c
```

The Makoto reader extracts the emitted helpers, checks the source and model
pins and fills the C harness template. Its arithmetic uses 128-bit
intermediates for the complete 64-bit input range and the seven tested element
widths. Synthetic C allocations always fail.

The [reservation observer](../production/reserve.mkt) runs `vec_try_reserve`
of the interpreter on 24,608 rows, with the frame of the intrinsic at an
element type of each width in `elements.mkt`. One element is larger than the
byte budget. The interpreter also grants large logical allocations to check
its capacity calculation. A list of refused positions checks that neither a
fit nor a refusal for the size asks the allocation oracle.

The shell compiles both on disposable copies. It requires ordinary exits and
the expected diagnostics for all ten single-edit programs. The byte harness
checks five more edits of the C helpers in one invocation, and the observer
five changed copies of the interpreter. The `layout` mode is shared with the
linked type inventory check. The surrounding store audits reuse a single
temporary Makoto build per process. `RESERVE_AUDIT`, `RESERVE_OBSERVER` and
`MAKOTOC` select built programs.
