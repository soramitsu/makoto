# Initial register images and direct requests

Run the portable fixture with a Kamotsu built from this checkout.

```sh
sh formal/native/reconciliation/initial_bank/test.sh
```

Pass a compiled `initial_bank` executable as the optional first argument.
The fixture uses `jq`, `xxd` and `shasum`. It checks the generated source
and register order for 1,214 synthetic registers, ten reset modes, direct
ABI reconstruction and all six changed requests. It also checks that
missing declarations, inconsistent widths, a truncated command, invalid
observations and missing control sites fail without producing output.
The full driver fixture exercises 1,391 C and Sail register names,
including four vector storage types and three option registers.

* `driver RAW TYPES SOURCE SCHEMA MODES` receives the direct C driver,
  its model declarations, Sail text, the [declaration reader](../concrete_abi/src/declarations.mkt)'s
  JSON projection and [reset mode numbers](modes.json). It emits an ordered
  JSON register map on the first line and the C program on the remaining
  lines. The C code checks both GIC tags, emits the selected registers
  and forks one isolated child per mode.
* `full RAW MODEL SOURCE SCHEMA TEMPLATE` checks the C declaration census
  across the model, allows only the source-only `__isla_vector_gpr`
  switch, then extends the selected register map in Sail name order.
  It fills the [sequence harness](../closure_run.c) for the
  [full-register comparison](../closure_trials/README.md).
* `requests PLAIN INPUTS` reads the direct log and 35-word little-endian
  commands. It uses the first row in each pair and reconstructs register
  and vector expectations without consulting the helper result stream.
  The caller separately checks duplicate outcomes.
* `suite PLAIN INPUTS` appends the six negative controls at indices
  4,180 through 4,185. Each substitution must have exactly one site.

## Port checks

The Makoto and previous readers agreed on the 1,327 selected registers
of a local model projection and generated identical 212,707-byte C
programs from a representative direct driver. Clang accepted the result
with the Sail and GMP headers. Two smaller synthetic projections agreed
in register order and output bytes. Both readers refused nine malformed
schema or source cases and 21 bad command, observation or control cases.

A synthetic run with 4,180 paired observations reproduced all 18,030,898
request bytes and the 18,051,357 bytes including controls. The checked
release including the full driver replayed 4,948 goals, matched the locked
rebuild and passed all 1,114 native tests and examples. The host
transport test used a stand-in for the
linker and process output. The local model differs from the pinned policy
model. A fresh [concrete execution](../concrete.md#reproduction) still
requires the original object, model and interpreter environment.

The full driver agreed with the previous reader on two synthetic
1,391-register projections and 12 refusals. On the local C model both
readers refused the original declaration order. Five register declarations
occur after the prefix read by the host. Moving those declarations into
the prefix in a scratch copy produced identical 237,579-byte programs
with the same Clang errors from the anonymous exception union. Naming
that union `variants` as expected by the sequence harness yielded
identical 237,588-byte programs that passed Clang syntax checking.
Using the same adjusted layout and 2,573 synthetic signatures, the
two hosts generated the same 542,576-byte C program and register order.
Clang accepted this driver too. These comparisons do not qualify the
adjusted model for execution.
