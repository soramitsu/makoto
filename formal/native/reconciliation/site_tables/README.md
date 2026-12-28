# Ordered call sites

The [Makoto checker](src/main.mkt) reads the local write traces, formula
references and scalar guards for 4,817 programs. It matches the required
guards to path events and distinguishes direct, shifted and conditional
helper cases. The invocation stage checks the full ordered partition
against the decoder labels, gates and verdicts. It sorts each ticket
table by program and then by the original ordinal, which matters when
several calls select the same program.

The [archive host](../operand_proofs.py) authenticates the parent modules,
invokes the [observation reader](../inner_replies.py), and checks the
Lean logs and final report. Use a matching Kamotsu and makotoc on PATH.
The four stage options are `--run-plain`, `--run-guarded`, `--run-builtin`
and `--run-invocation`. The [full sequence](../inner-paths.md) lists
their inputs and the other stages needed to build the proof.

Run the synthetic comparisons with jq and shasum from the repository root.

```sh
sh formal/native/reconciliation/site_tables/test.sh
```

The fixture compares the scan and four complete Lean modules with hashes
from the original generators. The partition has 10,495 plain sites, 71
guarded sites, 330 builtin sites and 339 replies. The negative cases
change the operand references, events, helper classes, guards, site
identities and order. This checks table construction separately from Lean
replay on the original packet.
