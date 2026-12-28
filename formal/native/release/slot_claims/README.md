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
python3 "$release/literal_format_progress.py" --slots "$IMAGE" "$CORE" "$work/literal"
sh "$release/slot_claims/test.sh"
```

The [host](../literal_format_progress.py) traces the real instructions
and compiles the path partition and candidate modules. Lean checks the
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

## Scalar writers

The [scalar renderer](src/scalar.mkt) consumes the independent Core
and instruction traces collected in [the host](../scalar_progress.py).
It requires a finite return, one capacity variable across the observed
stores and a matching static indirect store for each recorded site.
It orders events by instruction address, guard, offset and width. The
same [dependency pass](../term_bindings/src/term_bindings.mkt) retains the assignments needed by
the domain, return coverage and event declarations.

Run the direct stack stage once before checking the physical store proof.

```sh
release=formal/native/release
python3 "$release/link_slot_memory.py" "$IMAGE" "$work/direct"
python3 "$release/scalar_progress.py" --slots "$IMAGE" "$CORE" "$work/scalars" \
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
