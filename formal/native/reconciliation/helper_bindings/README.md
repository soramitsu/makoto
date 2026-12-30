# Helper bodies of two generated models

`qualify` compares 56 helper functions in the archived Sail 0.17.1 C model
with a fresh translation. It is a syntactic check of the C that Sail
prints. Callees, the Sail runtime and C semantics are separate obligations.

```sh
sh formal/native/reconciliation/helper_bindings/test.sh
sh formal/native/reconciliation/regenerated_binding.sh --archive old.c \
  --old-base old/src/v8_base.sail --new-base new/src/v8_base.sail [--model new.c] [--controls]
```

The first command needs jq and Kamotsu. The second accepts a directory of
built readers in `PROOF_READERS`. Use a Kamotsu build there for complete
models of 160 MB. The self-hosted driver repeats the contracts at run time
and is too slow for them. Without `--model` the archive is compared with
itself.

| Mode | Purpose |
| --- | --- |
| `qualify OLD NEW` | Bind all helpers, their static cells and the register layouts |
| `locations ARCHIVE OLD_BASE NEW_BASE` | Check the 55 pinned assertion lines and their three offsets |
| `controls ARCHIVE` | Renumber every helper, then require 15 named refusals |
| `regions REQUEST MODEL` | Print the lines, cells and hooks around named definitions |
| `pair NAME LEFT RIGHT` | Compare one helper and print its renaming |
| `profile REFERENCE TARGET` | Compare the definitions and layouts of `profiled_branches` |

A helper matches when one injective renaming of generated names maps the
older tokens to the newer ones. The two families of labels and variables
stay apart, and a name may not be captured or leave its scope. Static cells
must be created, initialized and killed once, in the matching hooks. The
reader accepts three changes that Sail 0.19 makes, after checking each:

* a failure call that no edge reaches is gone
* a match over all extension types has no failure branch
* an `else` block that holds only one `if` is printed as `else if`

The fixtures are short synthetic functions. Their expected values come from
the Python reader. To include the pinned model, set `HELPER_ARCHIVE`,
`HELPER_OLD_BASE` and `HELPER_NEW_BASE` for the test.
