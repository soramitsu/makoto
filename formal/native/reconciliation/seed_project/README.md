# Seeded retail proof project

Use a Kamotsu built from this tree, sh, jq and gzip. The portable checks
run without a recording or Python.

```sh
d=formal/native/reconciliation
sh "$d/seed_project/test.sh"
sh "$d/seed_checks/test.sh"
sh "$d/retail_seed_audit.sh" --controls
```

The [driver](../retail_seed_audit.sh) uses the [reader](src/main.mkt)
to validate the argument set, both driver copies and the workload,
unpack the cursor table, combine the checked modules and prepare 18
ordered proof stages. Only the sixteen independent batches run in
parallel. Each batch imports the freshly built RetailDraw. The driver
uses Lean 4.30.0, leanchecker and the [projection reader](../projection)
to check the sources, logs and dependency lists before writing the report.
Use a fresh output directory. The parser requires each option at most
once and accepts one to five workers.

The [portable fixture](fixtures/seed.gz) preserves the original table,
sixteen batch modules and certificate as one byte string. The expected
hashes in the test cover the original print list, staged inputs and final
report with a modeled parent project and proof responses. This tests
assembly independently of running Lean.

For the [full audit](../grouped-arm64.md), set `UNICORN_SDK` to the
Unicorn folder with `include` and `lib` and `MAKOTO_DRIVER` to the
self-hosted package driver. The shared [observer](../vector_segmented.sh)
collects the grouped program and Unicorn observations. Supplying
`--snapshot`, `--sail-source` and `--archive` together also checks the
uninterrupted run, register observations and all 33 PC records. The
archive supplies data only. See the [optional controls](../seed_checks)
for the waiver and linked traces.
