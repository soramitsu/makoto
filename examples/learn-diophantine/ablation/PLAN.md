# Direct search ablation

Before measuring any variant, fix the 45 original controls, rows
1, 51, …, 2201 in the existing 2,209-row order. Use height 10¹⁰ on
every row in every arm. Record work counts, excluding setup. No
wall-time comparison between arms is intended.

Use all eight subsets of three switches in the current planner.
Mask 0 is unmodified. Add the following bits to disable features.

| Bit | Intervention |
|---:|---|
| 1 | Cap the base prime at 251, including the supplemental primes. Keep powers through 997 for retained primes unless bit 2 is set. |
| 2 | Keep only first powers, including the prime 2. |
| 4 | Disable the explicit odd denominator-order test and its supplemental primes. Keep the standard square test including normalized units for enabled powers. |

Arm 8 is the older direct search, including its original ordering
and stopping rule. All arms must find identical extension sets. Check
the same nine arms on catalogue 087's common five at height 2,000,000
for a nonempty positive control, reported separately as row zero.

Compare each single change with mask zero on classes, probes and
primitive survivors. Report all other combinations to reveal interactions.
