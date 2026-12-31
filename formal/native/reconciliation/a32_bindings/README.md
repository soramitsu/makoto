# A32 flag writers and gated transfers

Run `sh formal/native/reconciliation/a32_bindings/test.sh` with Kamotsu,
jq and shasum on PATH. The optional argument selects a frozen binary.
The test derives a full-size synthetic inventory, checks expected outputs
against the previous reader and requires 34 malformed inputs to fail.

Each mode takes `bindings.json` and a JSON input. The reader authenticates
the plan before processing any requests. `boundary` takes one additional
file containing the concatenated Sail sources.

* `select` receives execution signatures, source and C fragments keyed
  by target, and prior count credit. It scans the 471 A32 declarations
  in the 2,573-target inventory and checks for flag writes on both sides.
  VMRS is excluded explicitly. It returns the names, both body hashes
  and operation counts for the remaining 68 targets.
* `bind` consumes projected rows, decoder headers, labels, programs,
  positions and ABI records. It derives the expected population from all
  ABI calls and checks the single-call gate and each argument width. The
  146 transfers retain their global ordinals and all 675 positions.
* `boundary` checks the 13 source and 15 generated PC, register and
  constraint definitions. It follows each concrete unknown reply to the
  return of the same temporary and retains both sets of body digests.
* `controls` emits 351 instruction and five helper edits from the two
  sets of bodies. The host submits each one to the original parsers and
  interpreters. It also checks a changed runtime against its digest.
* `report` verifies each projected row's identity and two body hashes
  against the selection, then totals statement visits and conversions
  and records helper digests.

The [packet host](../integrated_proof.sh) uses `--run-a32` to replay these
checks alongside the independent [instruction](../a32_reader/src/main.mkt)
and [runtime](../a32_trials/src/main.mkt) readers. The [A32 guide](../effect-a32.md)
lists the full archive inputs and limitations.

## Port verification

The paired comparison used the authenticated Sail source and the
reconstructed Armv9.4 C with SHA-256
`24bc355cd812478dd075b63e437a715087d75a0ee6017ee8ddd1b771afcd84e1`.
Its ALU assertion records line 42262. Both readers require 42344. The
private comparison changed only that location in the boundary input and
restored 42262 in the observing driver before linking to the reconstructed
object. The qualified model, object, line and report pins are unchanged.

Both readers matched on 68 projections, 856 source and 4,881 generated
statement visits, 308 conversion intervals, the source and generated
arithmetic and shift tables, all 357 refusals, and both native output
streams. The retained labels, signatures and position rows were combined
with synthetic gated headers and 57 fixture program IDs for the transfer
comparison. The generated Lean source matched byte for byte on that
input. A separate check matched 39 selection, transfer and boundary
decisions, including 36 refusals.

Lean 4.30.0 and leanchecker replayed the eight audited declarations in
`EffectA32Words`. The historical `OrderedSites` and `InnerJoinRows`
modules were unavailable. The remaining 334 declarations and publication
of the full pinned 37-module packet remain open.
