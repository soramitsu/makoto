# Arm dispatch recording trials

Run `sh formal/native/reconciliation/dispatch_trials/test.sh` with a
Kamotsu built from this checkout. An optional path selects a frozen
checker. The synthetic regression compares 69,760 trials and generated
C bytes with independent reference hashes. It changes selectors,
field widths, exception bits, the runtime pin and response framing.

The [audit driver](../dispatch_audit.py) stages the authenticated Sail
runtime, supplies the ordered observations, invokes Clang and runs the
probe. The Makoto program supplies the following operations.

- `harness TABLES MODEL REGIONS` copies the original exception types and
  generated dispatch regions into C with recording handlers. REGIONS
  contains the extracted regions in emission order, separated by LF.
- `expected SOURCE CHECKED` emits the request stream, expected response
  stream and compact coverage JSON, separated by NUL bytes. SOURCE is
  the ordered output of the [clause reader](../dispatch_clauses/README.md).
  CHECKED lists tags followed by an exception check in the generated C.
  Trial generation covers every T16 word, both signed extremes of the
  entry probes, each clause boundary, exception tests and all 32 low-bit
  combinations for nested guards. Each successful call also runs with
  an injected exception.
- `masks SETS` computes masks and matching words for batches of
  `[opcode width, ordered tests]` inputs using `std::bit_fields::match_field`.
- `runtime LIBRARY` checks the pinned hash of `sail.c` in the authenticated
  library inventory. `check EXPECTED OBSERVED` compares all response bytes,
  including the final line terminator.

See [the dispatch proof](../dispatch.md) for the full packet commands,
compiler and runtime dependencies, and the scope of the C observation.
