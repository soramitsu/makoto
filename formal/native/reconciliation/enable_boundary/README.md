# SVE access-check boundary

The [Makoto reader](src/main.mkt) checks the input definitions, two
register reads and the transfer to the architecture's exception handler.
The [host](../operand_proofs.py) supplies the pinned Sail text and C spans.
It asks [the C parser](../helper_syntax/src/main.mkt) to resolve local
jumps before passing the five statement lists to the reader.

* `project` extracts the helper definitions and checks the implementation's
  EL3 trap priority. Each of the 17 register getters must match both the
  Sail field range and the C template, with consistent temporary names.
* `boundary` follows the generated assignments and branches for an EDSCR
  read and for a 64-bit PC read. The EDSCR update must preserve the bits
  consumed by the decision graph. Its payload is opaque. The PC must
  reach the output argument with precisely bits 63 through 0 selected.
* `exits` checks the throw sequence and explores both directions of data
  tests in the ordinary and debug exception handlers. Each reached
  return must have a pending exception. This leaves the behavior of other
  called helpers as a premise.

Run `sh formal/native/reconciliation/enable_boundary/test.sh` with
Kamotsu and jq on PATH. It exercises small statement lists and 19
rejections. The [full replay](../inner-enable.md) also checks the
decision graphs, EL3 observations and Lean evidence.
