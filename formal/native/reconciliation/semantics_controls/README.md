# Edits, transcripts and the plan of the body proofs

[semantics_bodies.sh](../semantics_bodies.sh),
[semantics_flags.sh](../semantics_flags.sh) and
[semantics_threaded.sh](../semantics_threaded.sh) use this reader for every
check that does not read LLVM or C. [plan.json](plan.json) has the tables
that the retired Python drivers contained: the modules of each proof, the
register cells and fields, the Sail clauses, the false statements, the
altered functions and the malformed listings. The reader refuses any other
version of the plan.

| Call | Result |
| --- | --- |
| `plan PLAN` | the plan as compact JSON |
| `statement PLAN SECTION NUMBER MODULE` | the module with one false statement |
| `until MODULE THEOREM` | the module up to a theorem, with only the earlier theorems it needs |
| `failure SECTION NAME THEOREM STATUS MODULE LOG` | nothing if Lean failed first inside that theorem |
| `table LEFT RIGHT` | nothing if two program tables differ in data alone |
| `apart FOLDER NAME...` | nothing if the proofs do not mention the program |
| `audit PLAN LOGS FOLDER` | the number of theorems, with permitted axioms only |
| `files FOLDER NAME...`, `digests FOLDER NAME...` | SHA-256 of files or of `NAME.lean` |

A changed proof has to fail in the theorem that the plan names. That is the
last declaration above the first error. The bodies count theorems only. The
flags and threaded proofs count definitions as well. The flags refuse an
unknown name or a timeout as a reason, because such a control tests
nothing. The threaded proofs require exit status 1. The drivers require it for
all three, so a compiler that a signal or a limit ended has rejected nothing.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/semantics_controls/test.sh
```

[The recorded calls](cases.json) contain changed proofs, transcripts and
audits with the answers of the Python drivers. The test also compares every
edited statement and 383 shortened proofs with their digests.

[The test of the drivers](../semantics_host_test.sh) checks that only a reader
or Lean can reject a changed input. A missing program, a crash or a failed copy
has to stop the run. It needs no Lean and no built reader:

```sh
sh formal/native/reconciliation/semantics_host_test.sh
```
