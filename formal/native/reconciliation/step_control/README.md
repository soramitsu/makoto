# Step control reader

This package reads the Arm wrapper sources and the generated C for four
launchers, writes their Lean modules and reports, and applies the
controls that must fail.

| Launcher | Certificate |
| --- | --- |
| [`top_control.sh`](../top_control.sh) | [Sail and generated C step control](../top-control.md) |
| [`top_variant.sh`](../top_variant.sh) | [Wrappers after the compiler repair](../top-variant.md) |
| [`thumb_reset.sh`](../thumb_reset.sh) | [Thumb width from reset](../thumb-reset.md) |
| [`thumb_condition.sh`](../thumb_condition.sh) | [T16 branch condition](../thumb-condition.md) |

[`step_host.sh`](../step_host.sh) holds the shell operations they share.
It starts Clang and Lean, keeps the transcript of every command and
places the files of a packet.

Run the tests from this checkout with `jq` and `gzip`.

```sh
sh formal/native/reconciliation/step_control/test.sh
sh formal/native/reconciliation/step_control/drivers.sh
```

`test.sh` compares each request with recorded values. `drivers.sh` runs the
four launchers on small inputs with stand-ins for the other readers, Clang
and Lean. It checks that they refuse a changed plan, a slow machine, an
input replaced during the run and a reader that fails. It also replaces
each kind of reader call, Clang, the machines and Lean in turn by a program
that ends with status 0 and prints and writes nothing. No such run may
publish a report. With `EVERY=1` it does so for each single call.

Set `KAMOTSU` to choose the compiler. Otherwise pass an existing executable
to `test.sh`, or a directory with `step_control` and `proof_archive` to
`drivers.sh`. The package uses the C and Sail grammars of
`std::sail_syntax`. The self-hosted driver accepts at most 128 modules
and cannot compile it yet.

## Reading and lowering

* [`graph`](src/graph.mkt) turns a complete body into a forward control
  graph. Sail handlers keep the enclosing exception destination. C gotos
  and labels are resolved to instructions.
* [`lower`](src/lower.mkt) follows both sides of every test and both
  returns of a call that may throw. It tracks bindings, scratch values,
  the pending flag and register effects, and produces one decision tree
  for each wrapper. `live` mode also follows the length returned by
  `ThisInstrLength` and rejects a stale register read.
* [`wrappers`](src/wrappers.mkt) selects the fourteen wrappers and checks
  their C signatures and predicates. [`render`](src/render.mkt) shares
  equal trees and writes the Lean programs.
* [`width`](src/width.mkt) evaluates the four length helpers as integer
  expressions. [`classes`](src/classes.mkt) prepares the exception class
  bodies for [`exception_classes`](../exception_classes/README.md).
* [`gate`](src/gate.mkt) selects the T16 condition functions and the
  reset ABI. [`witness`](src/witness.mkt) states the helper observations
  in Lean.
* [`kernel`](src/kernel.mkt) writes the transcript, compares the axiom
  report with the queries and closes a report with the digest of each file.

## Requests

`batch REQUESTS.json` answers an array of requests in order, each with
`[true, value]` or `[false, refusal]`. Other readers use it for the C and
Sail bodies that this grammar covers.

| Request | Value |
| --- | --- |
| `["lower", kind, name, text]` | tree, rows, visited rows, parameters, divisors |
| `["body", text]` | C result type, name, parameters, statements, next word |
| `["rows", text]` | C result type, name, parameters, flat rows, words, next word |

The kinds are `sail`, `c`, `live` and `unfolded`. The last one also accepts
the calls that clear a bit vector in a build without constant folding. It
does not check the divisor of the instruction step.

`source FILE NAME` prints one Sail function and `definition FILE NAME` one
C definition, given its generated name.

## Plans

[`plan.json`](plan.json), [`variant.json`](variant.json),
[`condition.json`](condition.json) and [`reset.json`](reset.json) pin the
sources, models and traces. They also list the edits applied after
authentication and the theorems to query. Each edit must be refused by
the reader or change the tree.

## Limits

The readers accept only the wrapper forms described above. A refusal
prints one line and exits with status 1. The Lean programs state what was
read. The meaning of external helpers and the correctness of the readers
remain assumptions, as listed in [the certificate](../top-control.md#proof-boundary).
