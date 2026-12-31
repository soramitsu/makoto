# Typed Sail execution arguments

With `KAMOTSU` pointing to a compiler built from this checkout and `jq` on
the path, run from the repository root

```sh
sh formal/native/reconciliation/typed_calls/test.sh
```

The [reader](src/main.mkt) joins the direct log to the formal execution
signatures and Sail declarations. The fixture compares the generated
calls and six single-line variants with independent byte digests. Its
diagnostic checks use synthetic Sail output, including a wrong filename
and line. The test also accepts the path of a prebuilt checker.

For the [full qualification](../concrete.md), `concrete_replay.sh
--run-arguments` checks the pinned replay and signatures. A fresh run
calls Sail on the original source and each variant. An archive replay
regenerates the inputs and compares the files and recorded rejection
locations against the pinned report. The supplement checks its own
vector-length edit.
