# Arm system-access checks in the decoder

[The request audit](request_sites/README.md) recovers all eight
`AArch64_CheckSystemAccess` calls and both `AArch64_SystemAccessTrap`
calls in the repaired inner decoders. The generated `SystemRows.total`
result in namespace `NiuePay.InnerSystem` proves the transfer is
defined for every request in this class, with matching operands.
Rt is evaluated but omitted from the transactional permission key.
The two direct traps have exception class 24.

## Decisions and effects

[The Makoto reader](system_access/README.md) compares the ordered Sail and C
permission cases, including the default, forward case failures and
cleanup jumps. It checks the concatenation of the read bit, op0, op1,
CRn, CRm and op2, and recovers tests on the resulting 17-bit key.
[The proof](InnerSystem.lean) relates the C first-match scan to the
Sail list search, using distinct implementations of field selection.
It establishes equality for every rule list and input. The actual
32 rules are generated from the paired reader.

| First matching reply | Distinct keys |
| --- | ---: |
| Always allow | 13,352 |
| Always deny | 113,620 |
| EL-dependent | 4 |
| Empty implementation key | 4,096 |

The four EL cases also distinguish EL2 host configuration where
required. The empty implementation string has no match among the
324 tested strings in `ImpDefBool`. It reaches the failed assertion
at `src/impdefs.sail:694.20-694.21`. The decoder may bypass permission
checking entirely when transactional memory is disabled or depth is
nonpositive. The 4,096 count is a helper input count.

The check first considers branch target identification. A guarded
incompatible branch may request exception entry before any transactional
permission check. On continuation the projected transition preserves
or clears `BTypeNext` according to the current instruction, including
BR-family and BTI recognition. A later failure retains that update.
The direct trap checks target availability and exception level and
uses all seven syndrome fields of the current instruction. Both trap
kinds carry class, target, preferred return address, syndrome and
vector offset. [The combined handlers](InnerHandlers.lean) make
exception entry and transaction rollback terminal transfers and use
the state and fault returned by the shared external operations.

## Evidence and limits

The native driver initializes the repaired model and invokes the actual
transactional permission helper across the 126,976 returning keys for
all four current exception levels and both E2H values. The **1,015,808**
Boolean results match exactly. A separate process checks the exit status
and assertion location on the first empty-string key. The remaining
4,095 such keys are classified by the rules and omitted from the
native loop. The trial covers the helper directly and makes no claim
about which keys are reachable through ordinary instruction fetch.

The pinned input checks include the complete outer check template
and structural tests of fields, predicates and operation order in
the nested branch, syndrome and failure bodies. Fifteen changed
projections and four false propositions are negative controls.
The proof audit includes 151 declarations in 15 modules. The native
trial and the structural tests do not verify the extraction tools,
the Arm implementation of exception entry, memory rollback, the C
runtime or compiler. The projection assumes architectural fields
have their declared widths and correspond to the same machine.

Use the [inner-path commands](inner-paths.md#reproduction) to build the
required object and request evidence and run `operand_proofs.sh --run-system`.
The output includes the rule table, skip mask, driver source and
observed bytes. Archive mode rebuilds the expected answers from the
pinned inputs without running the driver.
