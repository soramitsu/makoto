# Memory call mutations

Run `sh formal/native/reconciliation/memory_challenges/test.sh` with a
Kamotsu from this checkout, or pass the path to a built executable as
its first argument. The portable fixture uses small source fragments
and synthetic symbolic results. It checks the entire edit plan, six
Lean controls, 16 one-sided checks and 22 refusal cases.

For [live regeneration](../memory-calls.md#reproduce), `plan` selects
the original requests and edits exactly one occurrence at each change
site. The [symbolic observer](../memory_sources.sh) runs the selected original
and altered bodies independently. The [native checker](src/main.mkt)
matches each request, requires unchanged path counts and histograms,
and checks that each coordinated edit changes the projection. It emits
the six Lean challenges and the unaligned store example. For one-sided
edits it checks the appropriate rejection, including any difference
between returned MemSingle partitions.

The separate [guard driver](../memory_controls.sh) passes the command
line to `options`, then uses [memory_guards](../memory_guards/README.md)
to select, alter and check the additional 18 inputs and 2,560 alignment
cases. The [symbolic executor](../body_execution/README.md) supplies the
independent Z3 observations.

## Qualification

The local comparison used the pinned Sail files and 258 synthetic
requests across the six memory instructions. All six instruction bodies
and the helper definitions taken from a reconstructed C model matched
the pinned C snapshot byte for byte. All 464
paths per side and all 2,560 normal helper cases ran through the actual
symbolic readers. The 258,830-byte source bundle and input report
matched the original Python drivers byte for byte. Missing and repeated
edit sites, six ineffective changes and two incorrect refusals produced
the same errors. The separate guard driver reproduced the diagnostic
list, partitions and full text report, including 1,824 aborts and 736
preserved partitions.

The original retail observation archive and matching C snapshot are
still needed to repeat this check on the published requests and replay
the generated Lean challenges in the complete dependency closure.
