# Symbolic checks of the batch

This library compares the [instruction effects](../instruction_effects) with the machine that proves the source rules, [`batch_machine`](../batch_machine). It replaces `isa_crosscheck_symbolic.py` and the analysis in `isa_crosscheck_paths.py`.

- `typed_steps` compares one instruction at a time. A context has the types of a machine state, and every value in it is arbitrary. The solver must refute any difference in a register, a flag, the next instruction or a memory transfer. Each kind of pointer has its own 64-bit base.
- `effect_routes` executes whole paths with the effects alone. It starts at the entry or at a loop head with the live locations of `batch_model`. The selector sum becomes one number after all 256 comparisons of neighbors have been proved. `violation` joins the claims of `batch_model` to one proposition.

Both use the claims of `batch_model`, so they check a second reading of the instructions against the same specification.

The program [`symbolic_batch`](../symbolic_batch) runs them on a file of 989 little-endian words.

| Mode | Output |
| --- | --- |
| `edges BATCH` | the destinations of every instruction, for `path_schedule plan` |
| `selector OUTPUT BATCH PLAN` | the terms of the selector sum, for `path_schedule pairs` |
| `replay OUTPUT BATCH PLAN ORDER` | the violation of each path as a graph |
| `audit OUTPUT BATCH EDITS` | the counts of the contexts and the edits with a counterexample |
| `selectors OUTPUT REQUESTS`, `answers OUTPUT REQUESTS ORDERS`, `graphs REQUESTS` | the symbolic requests of [`isa_checks`](../isa_checks) |

A mode with OUTPUT writes a new file and runs under [`run.sh`](../solver_terms/run.sh). A refusal goes to standard error. A read of an undefined register or stack slot is named there.

```sh
Z3=z3 sh formal/native/reconciliation/symbolic_batch/test.sh [TOOLS]
```

The test uses a modeled batch with 60 paths, not the linked one. Its expected values come from the Python audit of the same words. [`steps.sh`](../isa_checks/steps.sh) and [`paths.sh`](../isa_checks/paths.sh) check the linked image.
