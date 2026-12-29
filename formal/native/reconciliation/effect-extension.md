# SVE extension size guards

This [supplement](operand_audit/src/main.mkt) discharges the size premise
from the [single-loop qualification](effect-remaining.md) for all 20
extension calls. These are the same 140 argument positions at the
same execution sites, with five vector lengths in each of SXTH, SXTW,
UXTH and UXTW.

[RemainingExtension.lean](RemainingExtension.lean) proves that reaching
an extension call in the emitted decoder implies the operand program's
size requirement for every instruction word and input state. The
proof uses `InnerEntry.selected_path` to recover a successful prefix.
The first two early events are potential exceptions. A successful
prefix rules out the second exception. In SXTH and UXTH it would
have fired if bit 23 were clear. In SXTW and UXTW it would have fired
unless bits 23–22 were both set. Thus the two-bit size field is at
least 2 or 3 respectively.

The kernel checks the ordered labels against the four decoder entries,
the exact predicate for each bound extension site, and the threshold
required by every applicable program. `InnerCoverage.locate` links
the decoder and local call number to that same event body in the
ordered table. `NiuePay.RemainingExtension.discharged` supplies the
gate without assuming a legal width. `NiuePay.RemainingExtension.reached`
then composes the argument proof and the architectural transfer for
all 95 ordinary calls in this family. It retains the earlier entry,
access, runtime and projection assumptions. The separate 25 computed
DUPQ and XAR sites are checked by the [selector proof](effect-selectors.md).

## Replay

First replay the [parent packet](effect-remaining.md#replay). From
the repository root use the Lean 4.30.0 binary directory and a fresh
output path.

```sh
ulimit -S -s 65520
d=formal/native/reconciliation
python3.12 -OBS "$d/operand_proofs.py" --run-extension --remaining "$remainingdir" \
  --lean-bin "$leanbin" --jobs 2 --out "$extensiondir"
```

For archive checking omit `--lean-bin` and `--jobs` and replace
`--out` with `--archive`. The checker authenticates the parent,
extracts its 20 extension rows and checks the proof inputs, log
inventory and serialized report. Fresh checking runs Lean and
`leanchecker` and rejects five false threshold and group-size claims.
