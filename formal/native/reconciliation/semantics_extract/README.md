# Control flow and scratch lifetimes in LLVM text

This reader works on the complete `-O0` listing of the generated Arm model
and on six listings of the Sail runtime. It replaces the extraction in the
Python drivers `semantics_ir.py` and `semantics_bits.py`.
[semantics_ir.sh](../semantics_ir.sh) and
[semantics_bits.sh](../semantics_bits.sh) call it.

```sh
semantics_extract flow pinned LISTINGS flow.bin
semantics_extract bits pinned LISTINGS sites.json
semantics_extract symbols pinned LISTINGS symbols
```

`LISTINGS` is a folder with `armv9.ll` and one `NAME.c.ll` for each runtime
file. `pinned` requires the digests of the qualified build.
`extracted` accepts reduced and edited listings.

* `flow` writes the certificate that
  [SemanticsCheck.lean](../SemanticsCheck.lean) validates. It has the
  blocks, edges and events of every function, the live scratch cells on
  each edge and a rank for each pending exception. The report has the
  statistics, the runtime graph and the digest of the symbol names.
* `bits` writes the arguments of each call to a bit-vector primitive. The
  report says which functions receive a result descriptor.
* `symbols` writes the names in the order of the certificate and prints
  their summaries. [flow_paths](../flow_paths) reads both.

The extraction is not trusted. Lean checks the certificate, and the
[proof about it](../SemanticsFlow.lean) covers any table that passes. The
reader refuses text that it cannot classify. [plan.json](plan.json) has the
digests of the listings and of the archives, and the false claims about the
bit primitives.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/semantics_extract/test.sh
```

The fixture is a small complete model cut from the generated one. The
digests and refusals for it and for its changed copies come from the Python
drivers. On the full listing of 325 MB the certificate, the report and
all 7,703 sites were compared with them as well.
