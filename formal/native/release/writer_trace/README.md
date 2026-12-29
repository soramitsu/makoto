# Linked encoder writers

The Makoto interpreter reads the actual instructions of
`encoder::write_field`, `write_bytes`, `write_string` and `write_text`. It
keeps the cursor, output and source descriptors, callee-saved registers
and source length symbolic. It enumerates three layouts, both flags, the
callee result and, for String, validation success or failure. All code
words must be visited in the combined traces. A routine may have up to
128 instructions, with 128 steps per path.

[The fixture](image.json) records the four linked functions in the
release image with SHA-256
`7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d`.
The test covers all 120 cases and 67 instruction edits. The comparison
uses the original observers' normalized results. Each edit must be
rejected by the interpreter or produce a different table. The two
inverted comparisons also have exact table checks because Saniwa
regenerates statements for those altered images.

Run the tests from the repository root with a matching Kamotsu, jq and
shasum. Both scripts accept an optional prebuilt executable.

```sh
sh formal/native/release/writer_trace/test.sh
WRITER_CHECK_LEAN=1 sh formal/native/release/writer_source/test.sh
```

The [source checker](../writer_source/src/main.mkt) verifies old and
current operands in each signed `write_state` invocation, checks the
field, byte and String forwarding statements and matches the dependent
receipts to the linked code. The [source fixture](../writer_source/calls.json)
retains the relevant statements and observations. It drops source
locations and type annotations and reindexes the sole specification
function to zero. All six Lean modules must match the original generators.

[The release host](../span_writer_result.py) passes the observed code,
ordered Core fields and signed clauses to these checks. It submits the
result and the control to Lean and leanchecker. The span proof includes
a separate instruction interpreter in Lean. The Text proof also checks
all rows and rejected mutations with the independent register observer
in [encoder_calls](../../encoder_calls/README.md).

The [Core selector](../writer_source/src/selection.mkt) checks the
requested encoder and payload indices against the complete program.
The [receipt checker](../writer_source/src/summary.mkt) compares
the nested span proof with the published receipt, allowing the fresh
proof directory name. String inputs must match the archived bytes.
The checker verifies the observed row counts and binds the linked
instructions and control modules to the final report.

```sh
sh formal/native/release/encoder_span_result.sh "$validator" "$span" "$callers" "$work/fields"
sh formal/native/release/encoder_span_result.sh --string "$validator" "$span" "$strings" "$work/string"
```
