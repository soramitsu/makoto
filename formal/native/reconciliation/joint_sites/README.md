# Sites of the joint model

`joint_sites` checks the places in the generated Arm model that the shift,
block-size and tag proofs assume. It also prepares two kinds of transcript for
the memory trials.

| Mode | Purpose |
| --- | --- |
| `arithmetic RUNTIME MODEL SPANS` | Check the repaired shift helper, its eight callers and the 15 scratch values they use. Print the operands and body digest of each caller. |
| `stubs BODIES BASE FIRST SECOND` | Check the two size choices and the allocation tag reader against the Sail source. |
| `outside NAME MODEL SPANS CHANGED CHANGED_SPANS` | Require two models to differ in the definition `NAME` only. |
| `refusal TRIALS LABEL INDEX DETAIL` | Name the memory trial behind a refused comparison in the form that archived reports use. |
| `frames DIR COUNT SUFFIX...` | Join the replies of the first `COUNT` trials. Each reply has its 64-bit length in front. |

`SPANS` maps each definition to its byte range, as `compiler_views index`
prints it. A caller must recreate and convert its source before the shift and
convert its target afterwards. Each scratch value may appear only in these
statements and in its declaration, creation and removal.

`proof.json` has the modules, imports, rejected claims and report digest of the
joint proof. `integrated_proof.sh` reads it.

Run the test with a built reader, or without an argument to build one.

```sh
sh formal/native/reconciliation/joint_sites/test.sh [BINARY]
```

`fixtures/model.c` has the shift callers of a translated Arm model. Each large
body is cut to the statements around its shift. `fixtures/cases` lists edits
with the reason that `integrated_proof.py` gave for each.
