# Branch targets, guards and link-register writes

The earlier [branch proof](branch-helpers.md) interprets ordered calls
with a plan supplying the target, the link value and the branch choice.
Two instruction bodies can agree with each other and still compute the
wrong operands for that plan. For example, at `0x1001770e4` the word
`0x54001fa1` requests condition 1 and offset 1012. Setting the offset to
zero in both execution bodies leaves the earlier symbolic event table
unchanged. With NZCV zero the correct target is `0x1001774d8`. The edited
bodies target `0x1001770e4`. The outer source pins already reject either
edit. Here we also check the computations inside those pins.

## Coverage

[The Makoto reader](branch_terms/README.md) uses the authenticated
`instrs64.sail` and generated `armv9.c` identified in the
[instruction audit](decode-bodies.md). It re-extracts all five branch
execution routines on each side, checks their individual hashes and
requests raw solver states from the [execution interpreter](body_execution/README.md)
for every distinct reached argument list. Each path yields a separate
Sail and C event stream. Makoto reconstructs the typed operands, checks
the independent solver graph and generates the Lean modules.

| Execution routine | Sites | Requests | Normal paths per side |
| --- | ---: | ---: | ---: |
| Compare register with zero | 4 | 4 | 8 |
| Test condition flags | 79 | 78 | 156 |
| Test register bit | 3 | 3 | 6 |
| Direct branch or call | 25 | 25 | 25 |
| Register return | 5 | 1 | 1 |
| **Total** | **116** | **111** | **196** |

Counts are static. Both arms of 85 conditional requests are included.
The direct transfers include 19 calls with a link write. The register
returns all use X30 without pointer authentication. The reader retains
the PC-relative displacement and the generated C mask, checks that the
mask is 64 ones and reads the link increment independently. Each guard
refers to the actual first `X_read` or `ConditionHolds` reply. The two
arms must have the same producing call and test. The return target must
be the X30 read result. The reader records the `BTypeNext` reset before
`BranchTo`.

## Kernel results

* [BranchOperands](BranchOperands.lean) evaluates the extracted expressions.
  The input consists of the program, origin, registers and PC. The
  interpreter computes the 64-bit addition, the guard and the link value.
  `sound` relates this list of events to the earlier instantiated tree.
* [BranchOperandsBound](BranchOperandsBound.lean) checks both tables
  against all keys and decoder plans for arbitrary PCs. `total` proves
  that both evaluations produce the same nonempty event list at every
  covered branch site for arbitrary flat states. `binding` recovers the
  complete retired effect and branch-helper request from that list given
  successful reference execution with an in-range next PC. The range
  matters for RET because the reference takes the raw X30 value and the
  expression interpreter uses its low 64 bits.
* [BranchOperandsRun](BranchOperandsRun.lean) fetches the instruction
  from flat memory. A branch must obtain its event list from the relevant
  operand table. Its register writes and the request to the branch helper
  both come from those events. Other instructions keep the previous
  execution path. `retail` proves the [same projected comparison](branch-helpers.md)
  for all 20,069,979 steps, including the announcement list, final flat
  state, PC `0x340000000`, 96 output bytes and memory outside the reserved
  ranges. The known difference in the saved branch kind remains. The
  branch helper checks a weaker relation called `Visible`.

The source readers, Z3 simplification of guards, conversion to the
operand language and primitive summaries are trusted. These include
the PC and register views, bit operations, disabled sampling and normal
returns. The controls use EL0 with full-width addresses and no top-byte
ignore. The retail theorem assumes an inactive guarded control stack
(GCS), including for BL and RET. The boot checks in the separate C probe
do not prove that setting remains unchanged. Active GCS, faults,
interrupts, the full architectural state and the language semantics of
the two input texts remain outside the kernel result.

## Guarded control stack checks

The Python reader runs the 19 BL requests and one distinct RET request
with GCS absent and with GCS present but `GCSPCREnabled(PSTATE.EL)` false.
It requires the same operand program in both cases. The six direct jumps
must skip both feature queries even with GCS enabled.

For each BL and RET the reader also exercises two hypothetical active
paths per implementation. It checks both paths against an independent
list of calls and operands.

* On successful BL, `AddGCSRecord` receives PC + 4 before X30 receives
  the same link. The branch goes to PC + offset.
* On successful RET, `LoadCheckGCSRecord` receives the X30 reply and
  `GCSInstType_PRET`. The pointer write must use the pointer read plus
  eight. After resetting `BTypeNext`, the instruction must branch to
  the record helper's reply. The reader uses distinct symbolic values
  for X30, that reply and the current GCS pointer.
* When a record helper raises, the reader models the Sail exception by
  stopping at that call. For generated C it injects `have_exception` and
  follows the parsed control flow. It checks that C tests the flag
  immediately in the event sequence on both outcomes. The fault path
  must return without any subsequent projected events.

These checks assume pure feature queries. They inspect the caller of
each opaque helper. The effects of the record helpers, the conditions
under which they raise and the system's exception handling remain open.

## Controls

Four in-memory edits change both instruction bodies after authentication.
The original symbolic trees, expression templates and call counts remain
identical for each challenged request. Lean checks the actual site and
both decoded requests, then shows on each side that the edited program
disagrees with the reference plan and changes a successfully retired
effect. The witness has X17 equal to one and all other registers and
flags zero.

| Site | Coordinated edit |
| --- | --- |
| `0x1001770e4` | Discard the conditional offset |
| `0x1001770cc` | Write PC + 8 to X30 instead of PC + 4 |
| `0x1001849b0` | Invert the comparison with zero |
| `0x1001b8eac` | Test bit 1 instead of bit 0 |

The reader separately rejects two coordinated edits, returning to the
PC and negating the condition reply, and two one-sided edits to the
address mask and the link register.

Fresh extraction also checks 27 active-GCS mutations. Eight edits to
record operands, call presence, the checked return value or the pointer
update run separately against Sail, generated C and both together.
Three C-only edits remove a flag check or allow a call or return to
continue after a record fault. Each mutation preserves the inactive
projection for its challenged request. The [reader tests](operand_checks/README.md)
check these rejections and exercise missing paths, stale replies,
malformed widths and altered source or report bytes.

## Reproduce

Use the 827-module [branch archive](branch-helpers.md) with
`arm64/operands/branch-operands.json` and Lean 4.30.0. The following
rebuilds all 832 modules with Lean and `leanchecker`. Use the self-hosted
driver, jq and Python 3.12. The archived path needs only
the Python standard library. The [native archive reader](branch_archive/README.md)
checks the module graph, replay profiles and receipt bytes.

```sh
d=formal/native/reconciliation
bundle=target/services-02/qualification-field-20261220
work=$(mktemp -d)
export MAKOTO_DRIVER="$work/driver"
sh formal/native/selfhost.sh --prepare snapshot "$MAKOTO_DRIVER"
sh "$d/branch_operands.sh" --bundle "$bundle" \
  --extension "$bundle/arm64/operands/branch-operands.json" \
  --lean-bin "$LEAN_BIN" --jobs 6 --out "$work/replay"
```

Run `sh "$d/branch_terms/test.sh"`, `sh "$d/branch_archive/test.sh"`
and `sh "$d/operand_checks/test.sh"`
for the synthetic reports and mutation checks. To regenerate the
programs and run all edited-input checks, use the
[pinned source and solver setup](grouped-arm64.md#sail-execution).
Set `new` to the newer Arm `arm-v9.4-a/src` directory and `snapshot`
to `armv9.c.gz`. The observed run used Python 3.12 and Z3 5.5.0. Fresh
operands need the `z3` command and a Kamotsu built from the checkout for
[body_execution](body_execution/README.md). Python only replays earlier modules.

```sh
MAKOTO_TEST_SAIL_SOURCE="$new/instrs64.sail" MAKOTO_TEST_SAIL_SNAPSHOT="$snapshot" \
  sh "$d/branch_terms/test.sh"
MAKOTO_TEST_CORRESPONDENCE="$bundle" MAKOTO_TEST_SAIL_SOURCE="$new/instrs64.sail" \
  MAKOTO_TEST_SAIL_SNAPSHOT="$snapshot" PYTHON="$py" sh "$d/branch_operands.sh" --controls
PYTHON="$py" sh "$d/branch_operands.sh" --bundle "$bundle" \
  --sail "$new/instrs64.sail" --snapshot "$snapshot" \
  --lean-bin "$LEAN_BIN" --jobs 6 --out "$work/fresh"
cmp "$work/replay/branch-operands.json" "$work/fresh/branch-operands.json"
cmp "$work/replay/operand-reports.json" "$work/fresh/operand-reports.json"
```

The archive-only command replays the Lean results. The active-GCS
checks require the raw sources and run in the fresh command and the
seven-test suite. Their counts are separate from the 196 normal paths
and the four reader rejections printed by the driver.

Both recorded runs reused the 827 previously checked objects and checked
all five operand modules afresh, producing the same 16 theorem reports.
They used `--trusted-objects DIR` for the 809-module cache with
`--memory-objects MEMORY_DIR` and `--branch-objects BRANCH_DIR` for the
14 and four extension modules. A single directory with all 827 works
with only `--trusted-objects`. The driver compares all source bytes.
Only use this option with independently trusted compiled objects.

| File | SHA-256 |
| --- | --- |
| `branch-operands.json` | `440b20f390b2361430108fbf4fee2e49cbf466a568364633a7dc2c4eeb2c3dd0` |
| `operand-reports.json` | `ef952a27a2dfd14b3c09f354a7df732fffc07e90be96fe6001d8bbeea85c4611` |

## Terminal branch state

Add `--halt` to either replay command to include the
[final-return proof](BranchHalt.lean). This adds five conclusions and
one module to the 832-module closure. The recorded run rechecked all
six extension modules after matching the 827 prerequisite sources.
The separate `halt.log` and the source hash in `summary.json` identify
the extra result. The earlier operand JSON and its reports are unchanged.

The proof identifies the final RET from the previously checked exit
census and decoder. For every successful nonempty projected execution
ending at `0x340000000` the link register contains that address at the
last step. With the archived profile the branch kind remains the
incoming kind. With the later profile it ends at `RET`. In particular,
the measured execution starts with the old `DIRCALL` and finishes with
different raw branch states even though the final flat state, PC and
announcement list agree. This result concerns the projected models.
It does not assert a native observation of a new C build.

## Agreement at every prefix

Use `--prefixes` in place of `--halt` to include the terminal proof
and [four further conclusions](BranchPrefixes.lean). This brings the
closure to 834 modules. For the recorded replay, 827 prerequisite
objects had their source bytes checked and the seven extension modules
were rebuilt. The fresh extraction and the archived operand inputs
gave identical `prefixes.log` and `halt.log` files.

Given any successful projected trajectory with a final PC below
2^64, `cut` proves that every shorter run succeeds within that PC
bound. `paired` then constructs a common flat state and a common list
of announcements for the four operand machines at each cut. The list
has exactly one position per retired instruction, including an empty
position when no announcement was issued. Within each pair the
entire projected branch state agrees, including the raw kind.

* `prior` uses the earlier Sail branch helpers. Its counterpart is
  `original`, the archived generated C projection.
* `recent` uses the later Sail branch helpers. Its counterpart is
  `candidate`, the two-write experiment on the archived C.

The theorem covers all 20,069,980 cuts of the measured computation,
including entry and exit. It quantifies over surrounding memory, both
mode selectors and the initial last-valid bit. After a nonempty prefix
the two pairs also agree on the PC, taken flag and validity bits.
Their raw kinds can differ as proved at exit. All four runs use
the common projected instruction and memory programs. The
[preflight](sail-preflight.md) checks selected older and newer source
spans directly. The proof makes no claim about translation events,
other unmodeled helper effects or a new Sail compiler build.

The [matched replay](regenerated-sail.md) separately reads the complete
Sail 0.19 emission, checks the operand results and binds these projections
to the two actual branch helpers and reset continuation. The original
two-write experiment remains available for comparison.
