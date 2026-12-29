# MOPS setup and continuation

Use Kamotsu built with this checkout’s standard library, jq and shasum.

```sh
sh formal/native/reconciliation/mops_setup/test.sh
```

The optional first argument selects an existing executable. The fixture
pairs a short Sail SET handler with generated C syntax. It compares both
extracted rows with those in the four-handler tables, checks the two
complete Lean modules, and exercises rejected edits. Changing a legal
NZCV immediate also changes the generated equation.

## Inputs

For the following commands, `KIND` is `cpy`, `cpyf`, `set` or `setg`.
Each input argument after the kind is a file of at most 1 MiB.

* `source KIND SAIL` checks the two Sail fragments against their
  operation-specific patterns. It returns the prologue identity and
  size limit, then the continuation identity.
* `extract KIND C` follows the Prologue arm through the pre-size call
  and writes the bindings, abort condition and four result expressions.
* `evaluate KIND C` follows the other arm through the stage-size and
  exception checks. It writes the stage count and the ordered events
  with their path conditions.

The C evaluator tracks locals by name using `std::byte_map`. It copies
the environment for each arm, then merges the values under the branch
condition. Unsupported statements and excessive nesting fail closed.
The recursive block reader has a depth budget of 64. The [memory
audit](../integrated-memory.md) binds each row to its Sail and C
fragment digests before generating the proof modules.

* `setup-lean EFFECTS IntegratedMemoryExtracted.lean.in` renders the
  four setup equations in the order CPY, CPYF, SET, SETG.
* `gate-lean RESUME IntegratedMemoryGate.lean.in` checks the ordered
  stage expressions and exception tests before rendering the
  continuation module.

The templates preserve the independent Lean definitions and proofs.
Only the equations read from the C handlers vary. The fixture tables
omit the source and code digests, which the renderer does not consume.

## Comparison with the previous readers

The local release verifier accepted all 4,913 native goals. The locked
build reproduced the executable, Ofuda and evidence, and all 1,049
native examples agreed with the interpreter.

The implementations agreed on 40 accepted inputs and 86 refusals. All
four Sail handlers and three raw C prologues passed. The local C
projection formats exception jumps differently from the pinned build.
Both readers rejected the raw SETG prologue and all four continuations.
Changing only the spacing at those jumps in a disposable copy gave
identical 1,978-byte setup and 1,932-byte continuation tables and
identical 3,194-byte and 1,424-byte Lean modules. The two callers also
reproduced both tables and modules and rejected 14 invalid inputs.

Lean 4.30.0 and leanchecker replayed the six memory modules with 264
distinct setup observations, covering 50 audited declarations. Lean
rejected all 14 false claims. Changing the SET flags from 2 to 6 in the
fixture left an unsolved goal in `extractedSet`. Replaying the pinned
archive and the two linked Arm objects still requires the original
[qualification inputs](../integrated-memory.md#reproduce).
