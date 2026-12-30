# Lean scheduling for the linked batch comparisons

The [carry proof host](../carry_verify.sh) stages both proof trees in
fresh directories. The [shared worker harness](compile.sh) runs Lean
and leanchecker, passes completions to the scheduler and propagates worker
errors. The [Makoto generator](../baseline_checks/src/proofs.mkt)
reads the generated sources, compares the two
inventories and matches the lifted adapter and timing driver to the proof
inputs. A missing shared file and a changed one both invalidate the join.

The graph uses submission ordinals. Generated imports have one module per
line and may have a trailing Lean line comment. `Std` comes from the
selected toolchain. The scheduler checks a snapshot after each completion,
so an unrelated slow proof need not delay a newly eligible job. The three
slot limit includes jobs already running. A job only counts as complete
after both checkers succeed. A pending graph with no active or eligible
jobs is cyclic. The generator compares each worker's Lean version and
checks that the source digests still match.

The [worker harness](compile.sh) feeds completion ordinals to the same
scheduler through its line-oriented `ready` interface. A failed child
returns its exit status before any downstream compiler is launched.

The [dependency plan](dependencies.json) gives the exact printed lines
for 87 theorems through the capacity proof. The `proof` command accepts
other messages and duplicate copies of these lines. The `grouped` command
requires exactly one report for each of the 69 grouped declarations.
It admits the explicit no-axioms message or the three permitted dependency
lists in [reports.mkt](src/reports.mkt). Both commands reject incomplete
logs and emit the selected messages in theorem order. The LLVM selector
and standalone adapter use their own checkers.

With a matched `kamotsu` and `makotoc` on PATH, run
`sh formal/native/reconciliation/lean_schedule/test.sh` from the repository
root. The fixture checks the exact dependency edges and available work
before and after each completion, version disagreement, invalid graphs,
driver substitutions and changes to shared files. For the retained
[batch comparisons](../README.md), use `carry_verify.sh --compare` with
the original archives, trusted tools and a new output directory. That
command compares the two proofs. Run each release's individual verifier
for its source certificate and locked rebuild.
