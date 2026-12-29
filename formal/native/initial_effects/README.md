# Linked constructor checks

```sh
d=formal/native/initial_effects
sh "$d/test.sh"
sh "$d/check.sh" "$image" "$core" "$out"
```

The launcher snapshots the linked Darwin image and checked Core together.
The [image reader](../image/src/main.mkt) obtains the retained function
ranges and loader index. The Core evaluator selects the matching variant
arm, evaluates register assignments and serializes the returned fields at
their Darwin alignments. The ARM64 interpreter reads its constants from
the immutable text segment and tracks the indirect result separately from
the stack. Saved FP, LR and the stable stack guard retain their identities
through spills. Each tag must return with all result bytes initialized and
the original frame restored. Together the paths must cover all but one
instruction per routine. The guard suite checks the failure branch and
its callee separately.

The checker prints a report and two independent byte tables as Lean
equalities. An executable change can still make an equality false.
The launcher publishes the report and `ShaInitial.lean` and `.olean`
only after Lean and leanchecker accept. The `samples` command emits raw
observations for guard proofs. The `source` command accepts a JSON object
with `fn`, `types` and `tag` and prints the original binary state for
digest checks. Neither command on its own proves equivalence.

The reduced fixture preserves functions 6 and 18 and types 0 through 2
from the checked `d9d7ac1d` build. The sparse, non-executable image keeps
the two ranges, the 32 bytes at offset 48304 and the 256 bytes at 48624.
It also retains the segment, library and guard names referenced by the
reduced index. The other bytes are zero. The test compares the report
and the hashes of both outputs with the original evaluator. It checks
invalid tags, changed code and layouts, incomplete coverage, loader
changes and an executable edit that breaks a byte equality. Run the
second command above with a complete image for independent replay.

The `baselines CORE` mode returns the unmodified source values in order,
the 104-byte SHA-256 context followed by four 216-byte SHA-512 contexts
in tag order. Digest replay uses these bytes without depending on the
linked constructor implementation. The test compares them with the five
individual `source` invocations and rejects a duplicate constructor.
