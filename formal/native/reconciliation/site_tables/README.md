# Ordered call sites

The [Makoto checker](src/main.mkt) reads the local write traces, formula
references and scalar guards for 4,817 programs. It matches the required
guards to path events and distinguishes direct, shifted and conditional
helper cases. The invocation stage checks the full ordered partition
against the decoder labels, gates and verdicts. It sorts each ticket
table by program and then by the original ordinal, which matters when
several calls select the same program.

The checker reconstructs every path chunk used by the ordered witnesses.
It finds nested replies in direct writes and local histories, binds bit masks
to the matching `DecodeBitMasks` event and renders the Lean argument
bounds for each `.oracle` expression. The final partition checks that
exactly one earlier ticket covers each call and that 11,063 calls need
no additional condition.

The [archive host](../operand_proofs.sh) authenticates the parent modules
and checks the Lean logs and final report. Use a matching Kamotsu and
makotoc on PATH. The stages use `--run-plain`, `--run-guarded`,
`--run-builtin`, [the reply stage](../inner-replies.md) with
`--run-availability`, and `--run-invocation`. The [full sequence](../inner-paths.md) lists
their inputs and the other stages needed to build the proof.

Run the synthetic comparisons with jq and shasum from the repository root.

```sh
sh formal/native/reconciliation/site_tables/test.sh
```

The fixture compares the scan, each hand-off and six Lean modules with hashes
from the original generators. The [synthetic inputs](availability.jq) cover
10,495 plain sites, 71
guarded sites, 330 builtin sites and 339 replies. The negative cases
change the operand references, events, helper classes, guards, site
identities, mask histories, expression arities and order. This checks table construction separately from Lean
replay on the original packet.
