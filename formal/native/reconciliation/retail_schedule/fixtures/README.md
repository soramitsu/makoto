# Retail PC schedule fixtures

`control.gz` is a 320 KiB zero-filled array with 116 control words
at their measured offsets. The preceding Python predictor supplied the
control table. The data represents neither executable code nor a valid
Mach-O file. Production audit commands reject its identity.

`report.json` is the original predictor's report for that array under
a temporary input identity. The fixture command accepts only the array
with the recorded digest. It predicts the full 33 phases from the seed,
including the SHA-256 of all 20,069,979 little-endian offsets. The two
production image identities remain separate.

The standalone regression checks this report, changes nine words,
inserts a new branch and tests valid and invalid scalar suffixes. Set
`RETAIL_ARCHIVES` to the timing archive root to apply the same edits
to the primary image and to its rebuild when present. Each retained
report must match every fixture field except the whole-image digest.

`checkpoints.json` holds the 17 states from the independent seed
certificate, starting with the initial cursor and seven zeros. The
schedule checker serializes the ledger fields into 96-byte little-endian
snapshots and compares all of them with the reference report. The Lean
seed proof checks the cursor separately.
