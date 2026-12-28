# Atomic decoder trials

The [closure reader](../closure_execution.py) runs this package in four modes.

* `corpus` emits the case list followed by the calls, schedule and initial
  memory in insertion order. There are 256 scalar trials and eight paired
  trials in each of two modes. The runtime replay uses the same requests.
* `driver DIRECT INVOKE` replaces the dispatch part of a generated C driver
  with a call to the top-level A64 decoder.
* `predict SAIL SEEDS` rebuilds 26 masks from the decoder, requires a unique
  match per input and visits every slot. It emits the masks and counts,
  the byte accesses and the register changes. The operands come from the
  register seeds and initial RAM. No measured endpoint enters this calculation.
* `verdicts FILE` checks ordered, successful Sail outcomes and totals four
  counters. The counters and their sums must fit unsigned 64-bit integers.
  The original reader accepted signed, unbounded Python integers here.
  Each decoded instruction still needs a positive step count.

The reader separately expands every endpoint and compares the ordered
C log, independent Sail log, predicted bytes and measured register bank.
[Full reproduction](../closure_state.md#reproduction) requires the pinned
inputs. The fixture uses reduced masks and two synthetic register banks.
Its hashes come from the previous independent implementation. With paired
`kamotsu` and `makotoc` on PATH, run from the repository root.

```sh
sh formal/native/reconciliation/atomic_trials/test.sh
```
