# Replaying scalar frame evidence

From the repository root run the following checks.

```sh
sh toolchain/frames-test.sh target/toolchain/makoto-seed
sh toolchain/derive-test.sh target/toolchain/makoto-derive
```

The fixture preserves the Ukehi statement and certificate for
`symbols::indexed_record#s105.overflow.1` from the compiler release with
Ofuda pin `3304fe149f59de37abbad6d9ad4de8fb78b378c3eb5de9dc956022b1f89af31f`.
Neither file ends with a line feed. The first test checks the statement
identity and the digest of all 756 signed cells, including unused
columns. It changes each of the 63 weights individually. The branches
contain 31 and 32 rows with 12 columns each. Controls change the index,
guard, bound, envelope and branch order. The second test regenerates a
claim from a package with two implications that force a guard false.
It rebuilds the outer bindings for a changed weight and a false claim.

## Scope

`makoto-derive replay-frames OFUDA PIN ARTIFACT EVIDENCE_DIR PACKAGE`
performs the checks of `replay-cases` and enables
`makoto-scalar-frames/1` on unprepared `makoto-linear/4` frames envelopes.
The authenticated source must still regenerate every statement and
establish it independently.

The scalar fragment can learn forced Boolean values from unconditional
clauses. An implication contributes its negated antecedent to every
clause derived from the consequent. When testing an assignment, only a
contradictory clause entails the opposite value. The test uses a private
copy of the current assignments. All trial assignments are discarded.
The rule considers at most 192 Boolean binders, 1,024 clauses and 262,144
clause visits. Exhaustion or an inconsistent assignment leaves this
replay unavailable.

Before lowering the checker substitutes earlier positive definitions,
uses exact literal list lengths and removes duplicate scalar premises.
The ordinary scalar selection budget is 64, reduced to 40 when a claim
observes an element. The read fragment handles a single distinct indexed
read in the claim and ranks up to six whole additional hypotheses.
A fresh variable represents each observed element. In every original
counterexample it can be assigned the actual element value. Repeated
reads of the same sequence at equal indices must agree. Dropping
unusable premises strengthens the obligation.

The regenerated graph determines every branch, row and column before
weight replay. The unchanged arithmetic kernel checks the whole ordered
set of matrices. A malformed receipt or a mismatched weight on a
recognized graph fails the command. Other supported wire shapes may
decode without earning a replay count. These tests do not establish
correctness of generated native code.

## Guarded element ranges

`makoto-derive replay-range-frames OFUDA PIN ARTIFACT EVIDENCE_DIR PACKAGE`
enables `makoto-scalar-frames/2` along with the non-frame rules in
`replay-splits`. Earlier modes keep `makoto-scalar-frames/1`. The selected
mode determines the rule before any weights are checked.

The second profile additionally considers a whole positive element
range hypothesis for the same named list as the claim's single distinct
read. The statement reader requires the same bound variable in both
guards and both observations. The upper index bound must be the list's
length or an integer literal. The element bounds must be zero and the
maximum byte or unsigned 64-bit value. The checker substitutes the actual
index from the claim throughout the predicate, including both guards.
An index outside the stated interval gets no element bound from that
instance. The same ranking, scalar premise limits, branch construction
and complete weight checks still apply.

The two `range-` files preserve the exact Ukehi statement and production
certificate of `symbols::type_code_in#s142.postcondition.4` from the
compiler release with Ofuda pin
`93d5a1abaed8e62b7c00de834a4e1771180ee5808ee58c6d5f389ea27e4a5970`.
The matrices have 37 and 38 rows of 15 columns. The test checks the
digest of all 1,125 signed cells and changes each weight individually.
A separate small example uses the byte bound directly. Its controls
change the asserted bound, both index guards, the index and the element
range. An unrecognized quantifier can decode as evidence but earns no
replay. The statement digest check rejects a changed statement.
