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

[drivers.json](drivers.json) names the present sources of each recorded
program for `dependencies`. `step_control/src/gate.mkt` writes the C
declarations of the trial programs, and `joint_build/main.c` is the main
function of the joint build. `static` lists the drivers that may not read the
runtime. The scripts looked for the same names in the Python drivers and
everything these import.

Five entries remain under `issued`: `zstep_model` for the closure programs,
the RAM trials, the replay and the supplement. No source of these programs
names it. The scripts found it only in other drivers that the modules of these
programs imported, the retail run and the Thumb reset. So these five entries
are copied from the issued table and are not confirmed.

[replay.json](replay.json) has the counting body and the two wrong bodies of
`update_fbits` for the repeated executions.

The first line of a generated Lean module and the driver names in
`repair.json` stay as issued, because recorded reports contain their digests.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/runtime_sources/test.sh
```

An executable can be given as the argument. The test needs `jq`. Its 119
cases use the original `sail.c`, the committed Lean modules and small
listings. The expected digests and refusals come from the scripts, except for
the refusal of `joint_link` in a static driver. That name did not exist then.
`own` is the reason of this package where the script gave none.
