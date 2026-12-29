# Writer instruction budgets

Run both tests from the repository root using a Kamotsu built from this
checkout. Each test also accepts the path to its released executable.
The first checks 12 public writers, four guarded fixtures, unreachable
padding and 16 malformed inputs. The second checks guard order, transport
of the four return theorems and 13 refusals.

```sh
sh formal/native/release/writer_ranks/test.sh
sh formal/native/release/writer_branches/test.sh
```

The host reads the linked image and the archived callee reports. Makoto
decodes the instruction bytes in address order, binds each bulk theorem
to its Core entry and computes the maximum path cost using
`std::graph::weighted_costs`. A call pays the certified bound and continues
at the return PC. A tail transfer charges its callee once. A reached
cycle, invalid destination, trap or probe fails the check.

Use the same image, Core and proof directory as the library progress
run. Write each replay into a fresh directory.

```sh
replay_writers() {
    python3 -B formal/native/release/acyclic_progress.py --writers \
      --image "$image" --core "$core" --control "$proofs/bounds" \
      --bulk "$proofs/bulk" --acyclic "$proofs/reader-progress" \
      --utf8 "$proofs/utf8" --vector "$proofs/utf8/vector" \
      --scalar "$proofs/utf8/scalar" "$@"
}
replay_writers --out "$work/writers"
replay_writers --normal "$guards/normal" --reload "$guards/reload" \
  --unit "$guards/units" --out "$work/writer-fixtures"
```

Here `guards` is the proof directory named by the guard package report.
The fixture ranking follows the normal continuation at each stack
check. The `writer_branches` checker binds each normal-return declaration
to its source digest, the original six instructions and the failure
call to Darwin. Lean validates the original condition and the guard theorem
before transporting the return proof back to the real program. Both
modes check the generated source with Lean and `leanchecker`.
