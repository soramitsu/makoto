# Literal codec call domains

The [Makoto renderer](src/main.mkt) reads the linked instruction bytes of
the two public wrappers. It checks how the prefix length is passed and
where the formatter initializes its private cache. It decodes both branch
destinations and renders the [Lean wrapper proof](Wrappers.lean.inc).

The [machine observer](../literal_machine/src/main.mkt) traces the parser and all
four combinations of cache flags independently. Makoto checks the set
of direct transfers and matches each copy instruction with the observed
destination. Lean checks the symbolic slice conditions for each mode.
The [launcher](../literal_format_progress.sh) writes `domains.json` after those checks and independent
SAT witness replay.

Use Kamotsu from the checkout, the pinned Lean toolchain in `formal/lean`,
and a linked library and Core from the same build.

```sh
release=formal/native/release
sh "$release/literal_loans/test.sh"
sh "$release/literal_format_progress.sh" --domains \
    "$IMAGE" "$CORE" "$work/literal"
sh "$release/literal_format_progress.sh" --domains --replay "$work/literal" \
    "$IMAGE" "$CORE" "$work/recheck"
```

On library `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the inventory contains seven internal calls and four copy instructions.
The observed paths reach both `_memcpy` calls. The two `_memmove` calls
are unreachable under the helper's preconditions.
