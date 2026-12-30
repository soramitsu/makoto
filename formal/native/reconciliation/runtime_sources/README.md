# Text steps of the runtime audits

[Runtime repair](../runtime_repair.md) and [runtime replay](../runtime_replay.md)
compare the C runtime with Lean definitions that quote it. This package
checks the quotations, applies the edits, prepares instrumented and wrong
copies, reads LLVM listings and turns compiled rows into Lean tables. It
starts no compiler and no proof.

[mixed.json](mixed.json) and [repair.json](repair.json) hold the helpers,
edits, false claims and pins of the two audits. The commands are listed at
the top of [main.mkt](src/main.mkt). A refusal prints its reason and exits
with status 1.

* [cbody.mkt](src/cbody.mkt) and [quotes.mkt](src/quotes.mkt) require each
  quoted function to be the text that is compiled, and each GMP function in
  the quotations to have a contract.
* [probes.mkt](src/probes.mkt) inserts the operand probe and reads its counts.
* [controls.mkt](src/controls.mkt) makes the wrong bodies and the changed
  theorems. A changed theorem counts only if Lean fails inside it.
* [listing.mkt](src/listing.mkt) compares listings of both runtimes. Only
  `update_fbits` may change, apart from moved assertion lines.
* [links.mkt](src/links.mkt) and [reach.mkt](src/reach.mkt) find the
  recorded programs that can reach the changed function.
* [rows.mkt](src/rows.mkt) writes the table of compiled results.

The first line of a generated Lean module and the driver names in
`repair.json` stay as issued, because recorded reports contain their digests.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/runtime_sources/test.sh
```

An executable can be given as the argument. The test needs `jq`. Its 112
cases use the original `sail.c`, the committed Lean modules and small
listings. The expected digests and refusals come from the scripts.
