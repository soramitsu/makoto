# Extracted LLVM listings

The body proofs work on a few functions of a 325 MB listing. This reader
cuts them out, applies the edits that the proofs must reject and records
what each decoder reaches. It shares no code with
[semantics_images](../semantics_images), which translates the result.

| Call | Result |
| --- | --- |
| `narrow bodies PLAN PACKET MODEL SAIL FAILURE FOLDER` | the functions, cells and strings of the first image |
| `narrow flags PLAN MODEL SAIL FAILURE FOLDER` | every function below the listed decoders and bodies |
| `change SECTION KIND NUMBER PLAN MODEL SAIL FAILURE FILE` | one listing with one edit, and the name of that listing |
| `facts PLAN PACKET TABLE MODEL SAIL FAILURE` | the functions below five decoders, and which decoders each group of library functions completes |

`PLAN` is [plan.json](../semantics_controls/plan.json). `SECTION` is
`bodies`, `flags` or `threaded`, and `KIND` is `malformed` or `changes`. An
edit must find its text in the named function. `TABLE` is the text of
`InnerJoinRows.lean`, which names the 3,909 decoders. The retired Python
drivers contained the same steps.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/semantics_listing/test.sh
```

The fixture has the 47 functions of both images among short generated
decoders. Its digests come from the Python drivers. On the complete listing
all six extracted files and 44 edits were compared with them as well.
