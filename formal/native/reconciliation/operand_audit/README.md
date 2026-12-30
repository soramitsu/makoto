# Operand proof audit

The [Makoto checker](src/main.mkt) reads a source and its Lean dependency
log together. For each requested declaration it checks the namespace,
declaration order and allowed assumptions. The operand generators use one
ASCII namespace per file and simple identifiers in `#print axioms`.
The negative control generator writes one claim per line. Each claim
must produce its own Lean error at that line and a corresponding
`is false` diagnostic. A successful command, a crash, duplicate errors
or errors on unrelated lines cannot satisfy the check.

The [host](../operand_proofs.py) reads pinned archives, invokes Lean and
leanchecker, and compares the final report bytes. Use a matching
`kamotsu` and `makotoc` on PATH. The [stage definitions](stages.json)
supply the local module names, input and report pins, imports and
negative controls. Stages may only share an inherited module if their
source hashes agree. The execution stage requires disjoint parents.
Locally added sources cannot replace inherited modules.

| Driver option | Inputs and output |
| --- | --- |
| `--interaction` | Replay the two [interaction modules](interaction.json) without a packet |
| `--run-trials` | [Generate and compare the scalar helper observations](../operand_trials/README.md) |
| `--run-scalar` | [Resolve the scalar forms](../scalar_forms/README.md), check immediate guards and generate 201 typed expressions |
| `--run-condition` | [Check 1,022 decoder gates](../condition_entry/README.md) and 114,464 skipped decoder calls |
| `--run-replies` | [Join the helper tables to 550 guarded positions](../reply_rows/README.md) and render their Lean statements |
| `--run-arithmetic` | [Generate the integer range lemmas](../execution-write-arithmetic.md) and check the three signed shifts |
| `--run-closure` | Assemble the [closed argument programs](../operand_catalog/README.md) from all three operand families |
| `--run-entry` | Match [helper replies and condition reads](../execution-sites.md) to their call coordinates |
| `--run-paths` | [Match guarded events, throws and selector assertions](../decoder_paths/README.md) in instruction order |
| `--run-primitive` | [Bind 36 early uses of IT state and low-bit scans](../primitive_sites/README.md) to earlier proof rows |
| `--run-effects` | [Bind 64 SVE pattern-count bodies](../count_sites/README.md) to 176 calls and 80 operand rows |
| `--run-system` | [Check 32 permission rules](../system_access/README.md) and compare 1,015,808 returned bits |
| `--run-enable` | [Compare SVE access decisions](../enable_decisions/README.md) across 2,146 demand paths and 24 EL3 cases |
| `--run-observe` | [Resolve register reads and MOPS checks](../observations/README.md) before matching inner helper requests |
| `--run-requests` | [Pair early helper requests](../request_sites/README.md) and render their Lean source |
| `--run-lengths` | [Check decoder selector trees](../length_selectors/README.md) and join each arm to its ordered execution site |
| `--run-returns` | [Check pending transfers](../decoder_exits/README.md) and render the return graph and summaries |
| `--run-flow` | [Check physical control flow](../decoder_flow/README.md) against lexical event paths |
| `--run-sites` | Build the [ordered table](../ordered_sites/src/main.mkt) of 11,235 execution calls |
| `--run-plain` | Scan writes, locals and scalar guards for [4,817 programs](../site_tables/README.md) |
| `--run-guarded` | Match 71 guarded sites to early paths |
| `--run-builtin` | Resolve the helper rules at 330 further sites |
| `--run-availability` | [Match 339 reply sites](../inner-replies.md) and check the four families cover all 11,235 calls |
| `--run-invocation` | Select [11,235 ordered witnesses](../site_tables/README.md) |
| `--run-selected` | Check four feature slots in the generated Arm feature order |
| `--run-realized` | Combine the four [early helper proofs](../inner-paths.md) |
| `--run-completion` | Join argument supply to the [ordered return paths](../exit_index/README.md) |
| `--run-execution` | Connect return paths to [execution values](../execution-programs.md) |
| `--run-lookup` | Generate the ordered decoder table from execution targets and join headers |
| `--run-extension` | Select twenty complete [extension programs](../effect-extension.md) |
| `--run-selectors` | Check 25 [DUPQ and XAR positions](../effect-selectors.md) across 11,235 bindings |
| `--run-arguments` | Generate integer witnesses for [721 positions](../binding_tables/README.md) |
| `--run-policy` | Resolve and compare [decoder and execution replies](../binding_tables/README.md) |

With jq, shasum and Lean 4.30.0, run the fixtures and a fresh interaction
build from the repository root. The test reopens the resulting archive and
requires a changed source to fail.

```sh
leanbin=$(cd formal/lean && dirname "$(elan which lean)")
PATH="$leanbin:$PATH" sh formal/native/reconciliation/operand_audit/test.sh "$leanbin"
```

Without the final argument the test checks the parser, negative replay
diagnostics, module collisions, a full-size synthetic lookup table and
15 malformed extension, selector and feature inputs.
The table digest comes from the independent generator with 2,509 reversed
target names and 3,909 decoder headers. No archived proof runs in this mode.
