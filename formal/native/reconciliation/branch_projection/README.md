# Branch functions of a generated model

This command selects the eight branch helpers and the reset code from a
generated C model, and checks a finished projection report.

```sh
sh formal/native/reconciliation/branch_projection/test.sh
branch_projection select manifest.json model.c >selected.json
branch_projection target new selected.json tokens.json model.c >parts.json
```

The test needs jq and Kamotsu. `branch_routes manifest` prints the manifest.
`branch_readback generated` prints the tokens for the `Hint_Branch` and
`fetch` texts of the selection. The [branch interpreter](../branch_routes/README.md)
reads the parts.

| Mode | Purpose |
| --- | --- |
| `signature NAME HEADER FUNCTION` | Give the formal parameter its archived name |
| `select MANIFEST MODEL` | Extract the helpers and the function that resets the branch type |
| `target old\|new SELECTED TOKENS MODEL` | Account for every line that names the register |
| `locals ROWS` | Check the digest of all local declarations in the parsed helpers |
| `definitions REACHED OLD NEW SAVED` | Hash each reached body in both models |
| `verify REPORT INVENTORY` | Check a report against the inventory of all definitions |

`verify` covers the selection, the totals, the source revisions, the
recording summary and the address and context observations. The recorder,
protocol, profile and register witnesses have their own readers, and a
caller has to run those as well. `locals` accepts only the pinned model,
so the test covers its refusal and the printed digest. The other fixtures
are synthetic, with expected values from the Python reader.
