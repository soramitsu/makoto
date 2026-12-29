# Lean scheduling for the linked batch comparisons

The [carry proof host](../carry_verify.py) generates both proof trees in
a disposable directory. The [shared verifier](../verify.py) runs Lean
and leanchecker, passes completions to the scheduler and propagates worker
errors. The Makoto checker reads the generated sources, compares the two
inventories and matches the lifted adapter and timing driver to the proof
inputs. A missing shared file and a changed one both invalidate the join.

The graph uses submission ordinals. Generated imports have one module per
line and may have a trailing Lean line comment. `Std` comes from the
selected toolchain. The scheduler checks a snapshot after each completion,
so an unrelated slow proof need not delay a newly eligible job. The three
slot limit includes jobs already running. A job only counts as complete
after both checkers succeed. A pending graph with no active or eligible
jobs is cyclic. The host also submits every recorded Lean version for
comparison.

With a matched `kamotsu` and `makotoc` on PATH, run
`sh formal/native/reconciliation/lean_schedule/test.sh` from the repository
root. The fixture checks the exact dependency edges and available work
before and after each completion, version disagreement, invalid graphs,
driver substitutions and changes to shared files. For the retained
[batch comparisons](../README.md), use `carry_verify.py --compare` with
the original archives, trusted tools and a new output directory. That
command compares the two proofs. Run each release's individual verifier
for its source certificate and locked rebuild.
