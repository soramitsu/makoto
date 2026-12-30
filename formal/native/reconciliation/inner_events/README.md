# Inner decoder events

The [packet reader](../operand_proofs.py) loads the pinned source
and object reports and sends ordered rows to the Makoto checker.
`corpus` compares labels, ordinals, source targets and arguments,
surviving and pruned calls, field slices, C parameters and generated
arguments. It exposes the VMRS test, retains the floating-point
assertions and removes the two unreachable INS labels after checking
all their uses.

The `mark` command exposes early effects to the [lexical path
reader](../decoder_syntax/README.md) without moving their lines. `source` classifies the resulting
ordered calls. `generated` independently identifies the events in the
normalized C statements. The packet reader attaches each original
guard stack by its source-call index or C statement number. The exit
audit gets the unedited texts as well as the source observations.

From the repository root with a matching Kamotsu and makotoc, run
`sh formal/native/reconciliation/inner_events/test.sh`. The fixture
checks the adapted inputs, three exception kinds, eight helpers,
assertions, ordinary calls and 26 mutations. To use the pinned
artifacts run the [inner replay](../inner-paths.md#reproduction)
through `check_inner paths`.
