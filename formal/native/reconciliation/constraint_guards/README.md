# Arm constrained choices

[The reader](src/policy.mkt) reads the Sail files in packet order and
extracts the allowed replies at each location. The policy keeps
`Constraint_NONE` if every assertion for a key allows it. Otherwise
it selects `Constraint_UNDEF`, with the one permitted
`Constraint_FAULT` exception for `Unpredictable_LS64UNSUPPORTED`.
The switch replaces a unique fallback assignment. A second pass
reads each emitted case, checks its order and reverses the edit
against the entire input translation unit.

[The C checks](src/guards.mkt) follow each nested short circuit through
the final assignment to `sail_assert`. They check the operands and the
freshness of every Boolean and unit temporary. The filename, assertion
line and columns must correspond to the original Sail location.
The parser counts unguarded calls by key and rejects policy changes
to those keys. Four internal mutations change the operand, condition,
branch value and assertion.

[The proof generator](src/claims.mkt) checks the two AArch32 mode
constants, equality and assertion primitives and the exit observations
for `ALUExceptionReturn`. It emits the two ordered sets of enum indices
for the [Lean proof](../IntegratedPolicy.lean).
The [process host](../integrated_policy.py) checks input pins and calls
the independent enum, fallback, C return and kernel readers.

## Reproduction

From the repository root with a matching Kamotsu and makotoc, run

```sh
sh formal/native/reconciliation/constraint_guards/test.sh
```

The fixture builds 288 synthetic Sail calls, including 277 guarded
calls and eleven unguarded calls. It checks all nine edits, the
reverse transformation, 194 failures under the old policy, the
generated Lean bytes, and refusals for altered guards and ALU exits.
The reference patch and module hashes came from the Python reader.

For the sealed archive, set the paths from the [integrated
instructions](../integrated.md) and run

```sh
arm_check policy --archive "$archive/policy"
arm_check policy --constraints --archive "$archive/constraints"
arm_check policy --constraints --lean-bin "$leanbin" --out "$work/constraints"
```

## Comparison

The paired checks agreed on 337 accepted inputs and 160 refusals.
The two readers extracted all 288 calls from 22 digest-checked source
files. They produced the same ordered rules and the same patch on
the local translation. The guard tables and all 10,859 bytes of
`ConstraintRows.lean` matched. Lean and `leanchecker` checked both
modules with eleven declarations. Lean rejected all seven false
claims and a changed emitted permission.

The local C listing came from an earlier station. The comparison
aligned locations only at identical source lines and used an adjusted
switch temporary. For the host comparison it also changed the spelling
of the equality helper and three ALU temporary names. Both readers
refused the ALU body under the issued digest. With the controlled
model and its own body digest they matched all eight files and rejected
nine archive mutations. The issued joint build and its archive still
require the qualified inputs above.
