# Saved bytes across literal and scalar stores

## Literal formatter

The [native renderer](src/main.mkt) reconstructs the formatter's write
events for four cache states and nine source paths per state. It checks
the recorded branch choices and instruction counts against the independent
path partition. The [dependency pass](../term_bindings/src/term_bindings.mkt) keeps the symbolic
assignments used by each event or branch expression.

Run with the checkout's Kamotsu and the Lean toolchain pinned in
`formal/lean`. Use the linked library and the Core file from the same
release and a fresh output directory.

```sh
release=formal/native/release
sh "$release/literal_format_progress.sh" --slots "$IMAGE" "$CORE" "$work/literal"
sh "$release/slot_claims/test.sh"
```

The [observer](../literal_machine/src/main.mkt) traces the real instructions.
The [launcher](../literal_format_progress.sh) compiles the path partition and candidate modules. Lean checks the
events against [the independent model](../link_slot_memory_literal.lean.inc).
The first cache state also checks that replacing a reached output store
with a no-op changes the decoded event sequence. The standalone test
checks rendering, dependency selection and rejection of malformed traces.
It uses synthetic observations and does not establish a library proof.

On the library with SHA-256
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the 36 source paths reached ten of the 15 indirect store sites and both
copy sites. The report lists the other five stores separately. The
saved-byte theorem assumes valid inputs, bounded cache addresses,
separation of the saved byte from each loan and effects confined to the
stated windows.

## Private formatter caches

The public formatter and its private helper share the same symbolic
inputs. [The cache checker](../term_bindings/src/cache.mkt) selects nine paths and four
initial readiness combinations. The machine observer tracks the two
separate two-byte records. A missing cache entry must store the result
before setting its ready byte. A tag failure skips the body. A capacity
failure must leave both records untouched.

The checker compares the observed domains, removes identical guard and
goal terms and selects the live assignments for the Lean equivalence
proof. It also locates four instruction edits. The observer independently
executes each one. Run the real check on a fresh directory.

~~~sh
sh formal/native/literal_io.sh "$IMAGE" "$CORE" --output "$work/cache" --entry cache
~~~

On the same release, the 36 cases reached 145 words of
`_mk_reuse_fn86`. All four changed loads and stores failed. The Lean
source, compiled object, DIMACS, LRAT and report matched the previous
implementation. The standalone fixture checks the write ordering,
guard cancellation and proof text and rejects 20 invalid inputs.

## Scalar completion

[The progress checker](src/progress.mkt) consumes typed expressions
and guarded instruction counts from the independent Core and machine
interpreters. Each scalar entry must be a leaf. Direct branches stay
within the body. The checker groups return guards by path length,
balances the disjunction of budget tests and keeps just the assignments
required by the contract and coverage claim. Each path includes its
return instruction. Lean and independent LRAT replay check the result.

~~~sh
release=formal/native/release
sh "$release/scalar_progress.sh" "$IMAGE" "$CORE" "$work/scalars"
sh "$release/scalar_progress.sh" "$IMAGE" "$CORE" "$work/replay" --replay "$work/scalars"
sh "$release/controls.sh" progress "$IMAGE" "$CORE" "$work/controls"
~~~

For the image above, the 20 obligations cover 1,542 finite return
paths. The largest entry budget is 184 instructions. The concrete
two-byte store succeeds with its computed budget, fails with one
instruction and fails after changing the controlling branch to a
self-branch. The fast fixture covers grouping, unused assignments,
the Boolean store control, malformed traces and changed receipts.

## Reuse of a pinned scalar archive

```sh
sh formal/native/release/scalar_equivalence.sh "$IMAGE" "$CORE" "$reference" "$work/transfer"
```

Use the scalar archive independently replayed on the signed `cf2f34d6`
release. The [transfer checker](src/transfer.mkt) requires the pinned
report and exactly the 20 catalogued entries. It gets the retained Core
slots and file ranges from the image reader, reads the bytes from the
frozen image, and reconstructs every obligation from the independent
interpreter's observations. Each PC, instruction digest, Lean source,
return count and budget must agree. The checker also hashes all 60
`.olean`, CNF and LRAT files and requires the pinned object inventory.

This proves equality with the recorded obligations under the assumption
that the original reference replay was sound. Use the scalar completion
commands above to run a fresh kernel and SAT replay. The standalone
controls reject substituted archives without requiring the signed files.

## Scalar writers

The [entry selector](../slot_stack/src/scalar.mkt) checks the requested
names against the retained Core ranges and proposes indirect store PCs
from the linked instructions. The [symbolic interpreter](../../core_observe.sh)
supplies independent visits, guards and writes. The [scalar renderer](src/scalar.mkt)
requires a finite return, one capacity variable across the observed
stores and a matching static indirect store for each recorded site.
It orders events by instruction address, guard, offset and width. The
same [dependency pass](../term_bindings/src/term_bindings.mkt) retains the assignments needed by
the domain, return coverage and event declarations.

The [driver](replay.sh) uses the [same entry selection](observe.sh) for
fresh proofs and archive transfer. The remaining Python dependency is the
independent Core interpreter. Its `--observe-scalars` callback returns
symbolic terms for the selected entries, including the changed Boolean
write. The Makoto reader selects the instruction to change and checks
the two resulting traces. The driver checks the generated Lean objects
and replays the SAT refutations before publishing the receipt.

Run the direct stack stage once before checking the physical store proof.

```sh
release=formal/native/release
sh "$release/link_slot_memory.sh" "$IMAGE" "$work/direct"
sh "$release/scalar_progress.sh" --slots "$IMAGE" "$CORE" "$work/writers" \
    --physical "$work/direct"
```

To replay a single writer, use a fresh output directory and add
`--only payload::write_bool`. The host always checks the Boolean control.
It traces both cursor and value indexing in memory. Lean checks that
the first fits a one-byte buffer and the second fails on the same input.

[Bounds](Bounds.lean.inc) proves coverage and access bounds on the
source domain. [Spill](Spill.lean.inc) uses those bounds with the
separation and write hypotheses. [Physical](Physical.lean.inc) binds
each width to the fetched instruction and applies the
[store model](../slot_scalar_store.lean.inc). Omitting `--physical`
stops after the bounds, spill and Boolean checks. The standalone
`test.sh` covers both renderers and rejects malformed observations.

On the same image, the 20 writer traces contain 1,427 finite returns
and 1,935 store events across 58 sites. The reports separate 15 static
sites absent from those paths and 26 reached sites with other ABI roles.
