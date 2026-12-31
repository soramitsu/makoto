# MOPS dispatch and setup assumptions

With jq, shasum and Kamotsu built from this checkout, run

```sh
sh formal/native/reconciliation/mops_dispatch/test.sh
sh formal/native/reconciliation/memory_receipt/test.sh
```

An optional first argument selects a frozen executable. The test pairs
small decoder fragments with the [trial generator’s reference
tables](../mops_trials/fixtures). It exercises all 40 selector options,
three stages and four size encodings.

## Commands

* `labels INSTRUCTIONS ROWS SITES DEFINITIONS` joins the LoadStore
  table to the 40 earlier call sites. For each selected row the reader
  checks register slices, both feature gates where applicable, operand
  constraints, the stage arms, retry exits, option extraction and the
  call arguments in Sail and C. It writes labels with SHA-256 identities
  and the selectors used by `mops_trials opcodes`.
* `paths ROOT ROWS SELECTORS OPCODES` follows the first applicable
  root and LoadStore predicates for each opcode. A contradiction on
  fixed bits eliminates a predicate even if it mentions a register.
  A satisfiable predicate that depends on any free register bit fails
  the check. SET and SETG reach the copy tag first and require a second
  scan past that tag when the size field is zero. The output contains
  the 480 opcodes with their ordered SEE paths.
* `function NAME SAIL` extracts a complete Sail definition from its
  generated C name. The [setup evaluator](../mops_setup/README.md)
  receives these original bytes.
* `names` lists the definitions needed by `choices MEM STUBS HELPERS MODEL`.
  That command checks the physical tag-write assumption, the assignment
  of the 16-byte granule and all 11 choice results. Four handlers must
  each inline a false zero-size choice. The other nine helpers must
  return the single assigned boolean or 64-bit value.

The [memory host](../integrated_proof.sh) authenticates the inputs,
compares the independent Sail and C dispatch projections, and passes the
tables and exact function bodies to Makoto. The [joint proof
host](../integrated_proof.sh) reads the same setup tables.

## Comparison with the previous reader

The local release verifier replayed all 4,866 native obligations.
The locked build matched the original executable, Ofuda and evidence,
and all 1,039 native examples agreed with the interpreter.

The port matched all 295 LoadStore rows on the way to the 480 paths,
all 40 decoder labels using stand-in site numbers, and the 11 choice
results in the local projection. The readers agreed on 15 positive
runs and 136 refusals. On the portable fixture, the three complete
tables and all 40 individual Sail functions also agreed byte for byte.

Both hosts refused the unmodified local projection at an extra
`sail_match_failure` in the generated LoadStore dispatcher. The
[controlled C dispatch inputs](../dispatch.md) and the
[setup spacing adjustments](../mops_setup/README.md) were applied
only to a disposable model. Both hosts then produced the same 30,413
bytes of tables and both Lean modules. Both also rejected changes to
a helper, a feature check and the LoadStore predicate. These comparisons
used the original Sail packet and stand-in call site numbers. The
[archive replay](../integrated-memory.md#reproduce) still needs the
original site table, combined model and archived observations.
