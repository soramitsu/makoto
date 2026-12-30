# Ordered execution operands

This checker works with [operand_atoms](../operand_atoms/README.md)
and the shared [producer reader](../operand_sources/README.md). The
[packet driver](../operand_proofs.py) supplies authenticated source files,
runs Lean and publishes the original six artifacts. See the
[reproduction commands](../execution-operands.md) for the complete run.

```sh
sh formal/native/reconciliation/operand_replay/test.sh
```

The script accepts a previously built checker as its optional first
argument. Otherwise it builds a temporary package with `KAMOTSU` or
the first `kamotsu` on the path. It requires `jq` and `shasum`. Set
`OPERAND_LEAN_BIN` to the Lean 4.30.0 bin directory to recheck the
value module and run the negative Lean controls.

## Data flow

1. `orders INPUT` consumes batches of decoder names, original C, ordered
   calls and ABI types. For each group of anonymous arguments of the
   same type, it enumerates all nonidentity permutations. Each list is
   substituted in the actual C and read back at the original call.
   The LDRBT case returns the edited body for independent parsing.
2. The producer reader follows the original assignments and each edited
   pairing. `origin INPUT` checks which of two zero-valued initializers
   supplied each later copy. It checks a dependent alias using the
   actual extra assignment. The checker ignores the numeric order of
   generated identifiers.
3. `audit INPUT` takes the per-call observations, producer trees and
   exchange outcomes. It rejects inconsistent local bindings, incomplete
   exchanges, altered LDRBT evidence and unexpected coverage. It emits
   the summary, anonymous producer graphs and shared named bindings.
   `sample INPUT` runs the same reconstruction without the full-profile
   totals. The packet driver always uses `audit`.
4. `controls INPUT` builds 30 changes to the sampled source and C. The
   reader reruns the affected checks on every changed text. The guard
   change is deliberately accepted because path reachability is outside
   the claim.
5. `false` emits eight false propositions and the corresponding Lean
   modules. `diagnostics RESULTS` checks that each Lean process rejected
   its proposition. `verify FILES LOGS` reads the theorem names from
   both modules in order and checks the 21 value and 75 row reports
   against the three admitted dependency lists.

The small test uses generated calls in `calls.json`, artificial write
histories in `origins.json` and minimal source snippets in `mutations.json`.
`observed.json` covers four decoders from the reconstructed corpus.
`lean.json` contains the original reader's logs and propositions. The
standalone check reconstructs the row theorem names, while the packet
driver checks names from the actual generated Lean module. These fixtures
exercise the translation independently of the published C and report
digests. Only the complete run can qualify those inputs.
