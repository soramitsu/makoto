# Replaying an abstract arithmetic certificate

The two fixture files preserve the exact canonical Ukehi statement and
certificate for `emit::emit_literal#s28.termination.1` at compiler Ofuda pin
`8422f20537977768505a1d5b00a6dc2fcfa13248d9312f8a5d7eeae5f1fbff0f`.
The production selector emitted two ordered branches of 33 and 41 rows,
each with 26 signed columns. The test checks all 1,924 entries and changes
each coefficient separately. Both source files end without an extra LF.

Run `sh toolchain/observed-data-test.sh target/toolchain/makoto-seed` in
the repository root. The probe uses the Makoto parser, graph expansion,
wire decoder and the unchanged arithmetic kernel. It checks the archived
input without an observer or a supplied graph.

The `makoto-derive replay-abstract` command includes `replay-tree` and adds
the independent interpretation `makoto-observed-data/1` for a subset of
unprepared `makoto-linear/4` abstract receipts. Regeneration first checks
the authenticated source against every recorded claim. The new rule
rewrites terms by prior positive facts and selects whole hypotheses by
dependency. It assigns integers to observed expressions, retaining
nonnegative lengths and both guarded values of a Boolean decision.
An original counterexample would extend to this representation using its
actual observations. The expanded graph determines every branch, row and
column before a weight is used.

The rule handles contexts with more than 96 premises in a restricted
statement grammar. Unsupported source shapes remain outside its replay
count. On a reconstructed graph, a bad coefficient, missing branch or
arithmetic failure fails replay. `derive-test.sh` covers a disposable
two-obligation source package, including a rebound false decrease.
