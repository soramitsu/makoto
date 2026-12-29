# Independent mixed-counter matrices

Build Kamotsu from this checkout. Run
`bash formal/native/s1_counter_matrix/test.sh` with `KAMOTSU` set to that
executable. An optional first argument selects an already built driver.
The small controls need Bash and jq. See the [full proof
instructions](../../lean/audit/S1/COUNTER-MATRICES.md) for replay.

* `derive GOAL.json` reads just the statement, class and selector. It
  returns the width, signed branches, proof problem and preparation flag.
* `inventory INVENTORY.json` applies the same derivation to every goal,
  checks preparation, and exports the matrices, problems and statement
  trees for replay. Only the latter include the supplied term syntax.
* `project INVENTORY.json` also removes binders and length facts, changes
  selectors, inserts unsupported claims and changes a coefficient in each
  branch. The result counts the rejected edits.
* The shell launcher uses `stage` to authenticate both prior reports,
  pair the generated statements with the release inputs and compare the
  **completed** derivation against the production row hashes. It uses
  `archive` for exact membership and content checks, or `parents` and
  `report` to bind fresh Lean output. A fresh replay trusts only the
  supplied object tree after checking each regenerated parent source.

The reader tracks typed fields and scoped index binders. It checks
literal bounds and record substitutions before emitting a contradiction.
Direct lowering retains length constraints seen in unsupported hypotheses
and refuses unsupported claims. The graph visits gates in encounter order.
Opposing inequalities and negative cycles terminate a prefix while retaining
its signed rows for independent evidence replay. Syntax and fork recursion
have a depth budget of 256. Exceeding it fails the derivation.

The archive's producer hashes refer to revision
`75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f`.
The launcher reads those blobs from Git or a matching checkout selected
by `S1_HISTORICAL_SOURCE`. Makoto checks each original byte digest before
reproducing the original report's treatment of the self-referential pin.
No historical script is executed. The launcher accepts `S1_COUNTER_MATRIX`
and `S1_CALLS` to select already built native executables.
