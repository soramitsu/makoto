# Direct execution and the 24 published obligations

[LoanCounter.mkt](LoanCounter.mkt) puts a byte countdown and a nested
mutable slice call into one release. The entry point is empty. The
claims concern the two private procedures `count` and `step`, with
an exclusive array of two pairs. Each pair contains two rows of six
bytes and one flag.

This is a local, unreviewed `makoto-linear/4` release at S0. The
Core has 17,510 bytes. The Ofuda has 9,916 bytes and the 24 witnesses
occupy 7,242 bytes. The release had no assumptions and no open goals.
The same frozen toolchain independently verified the release and reproduced
its artifacts in a locked build with the evidence cache off and Lean
absent from the tool path. The [producer](loan_counter.sh) authenticates
all 34 files. It also checks refusal of an overlapping loan, a store
at byte six, a stronger callee precondition and a corrupted witness.

## From evidence to execution

1. [Rebase](LOAN-COUNTER-REBASE.md) checks the ordered statement and file
   identities, canonical decoding, the first sixteen loan witnesses
   and the two selectors for nested slices. [Weights](LOAN-WEIGHTS.md)
   checks the actual remaining eight witnesses in order, including 13
   branches and 309 signed rows. The 72 rows removed in the scalar
   projection have zero weight. The 237 retained rows agree with the
   scalar verifier. The semantic proof uses the scalar procedure bodies
   and regenerated formulas of the earlier Count release.
2. [Literal propositions](loan_cases/src/claims.mkt) interprets a Boolean
   as zero or one, instantiates the numeric environment of each expanded
   goal and derives its 85 retained scalar premises across the eight
   goals. All 31 omitted premises are present in the actual theorem
   types. They can be unused because the stronger arithmetic goals have
   already been proved. The older [transport proof](LoanCounterGoals.lean)
   is an independent cross-check, with seven negative cases.
3. [The release proof](LoanCounterRelease.lean) and
   [final theorem](LoanCounterFinal.lean) read the 24 text strings from
   the manifest inputs, parse the conjunction and check that the proofs
   have exactly the resulting types. The numbered statements affected
   by inserted calls are the postcondition of `count` and both goals of
   `step`. Replacing the text at positions 1, 16, 17 or 24 with `False`
   must give a type mismatch. The Core projection uses the same bytes
   as the receipt proof.
4. [Execution](LoanCounterExecution.lean) uses the two sets of receipts
   together. The first sixteen imply safety of the borrower graph. The
   final eight supply a safe scalar machine for each byte argument.
   The [product machine](LOAN-MACHINE.md) relates the two across every
   admitted prefix, including nested returns. The audit traverses
   declaration dependencies to require the current receipt proofs
   and exclude the old scalar acceptance results.

## Direct interpreter

[The reader](LoanCounterLoop.lean) takes scalar operations, local
numbers, guards, calls and results from the merged Core. It checks
the three-instruction helper as well. Calls use the extracted graph,
the actual plans and the suspended array slot. [One iteration](LoanCounterIterations.lean)
models a possibly occupied destination in slot 5 and the increment
temporary in slot 6. [The induction](LoanCounterTotal.lean) determines
the entire seven-slot terminal frame for every admissible input and
schedule. Both temporaries are empty on exit when the input is zero.

[The general rule](LoanCounterSafety.lean) computes weakest preconditions
over lists of operations. It takes local invariant, exact variant and
exit obligations about an arbitrary code value in this interpreter.
It proves the invariant at every reachable guard, progress with
sufficient fuel, and failure exactly when the number of permitted guard
evaluations is at most the remaining number of iterations.
[The application](LoanCounterValid.lean) discharges the obligations
for every program matching the counter code and the graph and call
projections. It allows a different legal writeback schedule at any
guard. For the released code, `count(n,p)` returns `n`, uses `n+1`
guard evaluations, preserves pair zero and updates exactly six bytes
of pair one. Both flags become 9, both initial bytes take the original
right flag of pair zero, left byte two and right byte one become 8.
The last dispatch runs even for zero.

The [interpreter harness](observers/s1_vm.mkt) and [Lean exercise](LoanCounterDifferential.lean)
ran all 256 `count` arguments and all 255 admitted `step` arguments.
Each trial used one array with byte `i` equal to `(n + 89*i) mod 256`.
The comparison checked the procedure, input byte, input array, return
value and 14,308 output bytes. The harness reported 1,622,357 interpreter
steps and 264,186 satisfied checks. No checks failed or remained
unknown. The VM also refused four invalid runs. Nine comparison
mutations were rejected. These runs test the correspondence to the
production interpreter. The Lean proof quantifies over every well-shaped
input array.

## Reproduction

Use Kamotsu built from this checkout. A focused check requires `jq` and
`shasum`. It compares three 511-call trace fixtures, the Lean assumption
audits and dependency walks, scalar transport and literal proof generation
with the original outputs. The [closing checks](loan_cases/src/closing.mkt)
compare all 16 borrower goals before transporting the arithmetic claims,
verify the six Lean assumption reports and check the recorded executions.
The focused test also exercises malformed goals, changes to
nine columns of a comparison row and altered dependency reports.
It regenerates the [29 caller proof modules](LOAN-CALLER.md) for
both loop layouts and counts their signed rows.
It generates the comparison rows from the byte schedule.
The archive and full runs below use the actual Lean observations.

```sh
sh formal/lean/audit/S1/loan_cases/check.sh
```

Add `--live` to build the [observer](observers/production.mkt) and [interpreter
harness](observers/runs.mkt) with the self-hosted compiler. `MAKOTO_SEED`
names it. The default is `target/toolchain/makoto-seed`. This mode compares
the three fresh traces
with the fixtures. For the original counter’s 24-goal inventory it also
checks the literal proofs and the transport to a representative scalar
inventory against the original source hashes. It regenerates the two
[receipt claim lists](LOAN-LOOPS-RECEIPT.md) from 27 and 29 fresh goals.
The [shared Core renderer](../../../native/core_tree/src/core_tree.mkt) prints a candidate JSON
tree and the byte numeral for each nested sample. The Lean encoding
theorems check that each tree encodes to the published bytes. See the
[driver release checks](open_cases/README.md) for independent verification
and the locked rebuild of the checker itself.

Set `prior` to the extracted Sail packet, `packet` to the dispatch
packet, `work` to an empty directory, and put
Lean 4.30.0 and `leanchecker` on the path for the kernel runs.

```sh
x=formal/lean/audit/S1
s="$packet/s1"
bash "$x/loan_counter.sh" "$s/combined" --trace "$s/rust.json"
bash "$x/loan_counter_final.sh" --literal "$s/combined" > "$work/LoanCounterLiteral.lean"
bash "$x/loan_counter_final.sh" --stage direct --bundle "$prior/s1" --combined "$s/combined" \
  --trace "$s/rust.json" --archive "$s/loop"
bash "$x/loan_counter_final.sh" --bundle "$prior/s1" --combined "$s/combined" \
  --rebase "$s/rebase/observed.json.gz" --weights "$s/weights/observed.json.gz" \
  --archive "$s/final"
```

The commands above check recorded data. To build the proof closure
from source and independently run the interpreter, use fresh outputs.

```sh
bash "$x/loan_counter.sh" "$s/combined" --interpreter --trace "$work/rust.json"
cmp "$work/rust.json" "$s/rust.json"
bash "$x/loan_counter_final.sh" --stage goals --bundle "$prior/s1" \
  --combined "$s/combined" --out "$work/goals"
bash "$x/loan_counter_final.sh" --stage direct --bundle "$prior/s1" --combined "$s/combined" \
  --trace "$work/rust.json" --out "$work/direct"
bash "$x/loan_counter_final.sh" --bundle "$prior/s1" --combined "$s/combined" \
  --rebase "$s/rebase/observed.json.gz" --weights "$s/weights/observed.json.gz" \
  --out "$work/final"
```

Repeated `--trusted DIR` arguments enable local incremental checks.
They require identical regenerated source and rely on the matching
local proof objects. The measured direct run rechecked five modules
and 103 theorem declarations against 421 such dependencies. The
final receipt run rechecked four modules and 141 declarations against
460 source-matched parents. The first sixteen witnesses and the eight
scalar witnesses were also checked separately.
To reproduce the release and source controls as well, use the pinned
`--kamotsu` and `--observer` tools with a fresh release path.

```sh
bash "$x/loan_counter.sh" "$work/release" --kamotsu "$compiler" \
  --observer "$observer" --interpreter --trace "$work/fresh.json"
diff -qr "$work/release" "$s/combined"
```

## Structured control

The [structured machine](LOAN-CONTROL.md) accepts arbitrary nesting,
early returns and labelled jumps. Its loop rule only requires a strict
decrease on a back edge. The [vacant slot proof](LOAN-VACANCY.md)
compares two implementations of suspended exclusive arguments.

## Open obligations

The readers, operational model and release still rely on the
production frontend, validator, Rust goal emission and observations,
as well as the previously stated fragment assumptions. The typed
parse checks these declarations against the published definitions.
The proof does not establish the meaning of every statement the
printer can produce or a translation of all accepted Core programs.
Arbitrary control flow interacting with loans, moves and destruction,
concurrent calls, host effects and refinement of the entire production
interpreter remain open.
