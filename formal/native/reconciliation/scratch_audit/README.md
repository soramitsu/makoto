# Inventories of the scratch cell audit

[body_scratch.sh](../body_scratch.sh) checks the [managed temporaries](../body-scratch.md)
of the reached C bodies. This package writes the input of each native
checker from the answers of the previous one, compares the inventories in
between and prints the report.

| Mode | Purpose |
| --- | --- |
| `rows`, `functions`, `headers` | definitions, words and statements for [scratch_layout](../scratch_layout/src/main.mkt) and [scratch_programs](../scratch_programs/src/main.mkt) |
| `matched` | one list of cell actions for every statement |
| `decodes`, `sites` | the statements fetched by each decoder, from [decode_programs](../decode_programs/src/paths.mkt), after decoding each word again with the [decoder tables](src/tables.mkt) |
| `requests`, `stopped`, `calls`, `covered` | the statements fetched on each path of a routine, from the `traces` of [body_execution](../body_execution/README.md) |
| `report` | cell counts and the canonical report |
| `controls`, `edited`, `probe`, `history`, `complete`, `job`, `followed` | the eleven changed statements and their runs |

A refusal ends with status 1 and names the reason. If the input does not
have the expected shape, the reason is empty and the driver names the mode.
`decodes-nofold` and `probe-nofold` read zero in `undefined_int`.

## Check

From the checkout, with jq and a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/scratch_audit/test.sh
```

The test takes an optional executable path. [inputs.jq](fixtures/inputs.jq)
generates 62 decoders, 35 routines, 971 sites and 808 requests. Every word
agrees with its tables. The former Python driver gave
[expected.json](fixtures/expected.json) for this inventory: the digest of
each document that it sent to a checker, the changed definitions and the
report. Its source was not changed for this. The native checkers and the
execution of the routines were replaced by the answers of the fixture. They
have their own tests. The altered inputs include a wrong word, decoder or
argument that agrees between the documents, and a wrong scope for
[body_scratch.sh](../body_scratch.sh).
