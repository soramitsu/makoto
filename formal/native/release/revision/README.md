# Source and revision bindings

Run `sh formal/native/release/revision/test.sh` with Kamotsu from this
checkout. The fixture supplies a synthetic tree, batch stream and verifier
messages, including two repositories and a path containing spaces.
It tests source ownership, transcript order, executable bits,
raw path ordering and failure cases. It does not sign commits.

The [composition index](../composition_index.sh) passes the original source proof
receipt, image entry counts and independent Core comparison to the
[Makoto checker](src/main.mkt). The image reader resolves both entry
tables against the same immutable library. The source binding checks the
two unnormalized Core hashes against the corresponding receipt fields.

For a manifest with a revision receipt, the [composition index](../composition_index.sh)
invokes Git on each repository named by the caller. The checker validates
the full commit IDs and repository inventory first. The [process adapter](observe.sh) captures
`rev-parse --verify`, `verify-commit`, `ls-tree -rz --full-tree` and
`cat-file --batch` at those commits. Local worktree edits do not supply
source bytes. The Norito commit signature must verify. The report also
records whether Git verified each dependency signature.

The [standard library reader](../../../../std/git_tree.spec.mkt) accepts
regular file entries in raw path order and checks each blob header, length
and delimiter. The checker recomputes the library export digest over all
tracked files, including the mode and raw path of each file. It then
matches every Ofuda source path and digest to a unique owner, verifies
the status messages and build fields and hashes the original receipt.
The intermediate streams and signature flags are internal observations.
Only a run that obtains them directly from Git checks the pinned commits.
