# Register access in Sail and generated C

[RegisterBodyChecked](RegisterBodyChecked.lean) proves the normal read values and writes of five register helpers in both projected models. The register number is any integer from 0 to 31. The register file and write data are arbitrary naturals, with each input taken modulo its declared width.

| Helper | Allowed widths in bits | Lean result |
| --- | --- | --- |
| `X_read` | 8, 16, 32, 64 | `xRead` returns the low bits of `RetailDecode.xreg`. X31 returns zero. |
| `X_set` | 32, 64 | `xSet` and `putXEq` give the unsigned write and the exact `putX` list, empty for X31. |
| `V_read` | 8, 16, 32, 64, 128 | `vRead` returns the low bits of `RetailDecode.vec`. V31 is ordinary storage. |
| `Vpart_read` | 8, 16, 32, 64 for part 0, 32 or 64 for part 1 | `vPart` gets the field at offset `part * width` via the extracted `V_read`. A 32-bit part 1 reads bits 63 through 32. |
| `V_set` | 8, 16, 32, 64, 128 | `vSet` gives the full write under the length condition below. `putVEq` gives the projected `putV` list. |

The projections use the non-`SYMBOLIC` Sail overloads. The reader checks `get_R` and `set_R`, the generated scalar wrappers and all paths through `read_gpr` and `write_gpr`. The `dispatch` theorem evaluates both sets of 31 arms, including their default case, through the named R0 to R30 and zR0 to zR30 declarations. `readBack` applies the resulting write list with [RetailDecode.updated](RetailDecode.lean) and reads 64 bits. A 32-bit write clears the upper half. The stack pointer is unchanged even on the discarded X31 write.

## Vector state

The source and generated `CurrentVL_read` select SVL when SME is present and PSTATE.SM is set, and NSVL otherwise. The `IsSVEEnabled` wrappers select the SME enable check in streaming mode and otherwise check for SVE and its original enable predicate. The reader checks both wrapper pairs structurally. Their underlying feature and system-register queries are parameters. The declared vector lengths are 128, 256, 512, 1024 and 2048 bits. Both inputs set MAX_VL to 2048. A normal `V_set` uses an active length of 128 when SVE is disabled and the current vector length otherwise. The proof accepts any active length from 128 to 2048 inclusive.

In the pinned source, `ConstrainUnpredictableBool(Unpredictable_SVEZEROUPPER)` reaches the `stubs.sail` call to `__UNKNOWN_boolean()`, defined as `undefined` in `prelude.sail`. The projection permits both Boolean replies. Clearing replaces the full 2048-bit register with a zero-extended value. The other choice updates its low active bits and preserves everything higher. The generated `zV_set` has only this latter update. Its vector helper indexes `op.data[m]` and copies to element `m` on the in-place path.

* `putVEq` proves agreement on bits 0 through 127 for both choices and arbitrary incoming high bits. `preservedZ` proves full equality for the preserving choice.
* `differentZ` bounds the generalization to arbitrary inputs. In a **synthetic** state with Z0 equal to `2^128`, writing a 128-bit zero at active length 128 leaves bit 128 set in generated C. The source clearing choice yields zero. This requires a preexisting high bit outside the adapter's input range.
* The [single-call adapter](vector_sail.c) and [continuous adapter](vector_continuous.h) import two 64-bit limbs per vector. `fromLimbs` proves that such values are below `2^128`. `importedZ` proves full equality on this domain. `stable` and `sequence` prove preservation and the same full register file after any finite list of valid `X_set` and `V_set` requests, with no projection between calls. Thus the hypothetical difference is unreachable from these imports by these writes. The theorem does not show that every possible instruction or system effect only makes these writes.

## Replay

Use Lean 4.30.0 and `leanchecker`, gzip and a Kamotsu built from this checkout. Run at the repository root with `kamotsu` on PATH and `LEAN_BIN` set to the Lean binary directory. Set `src` to `arm-v9.4-a/src` of sail-arm revision `329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`. The four files needed are `instrs64.sail`, `v8_base.sail`, `prelude.sail` and `stubs.sail`. Use the [pinned snapshot and runtime](grouped-arm64.md#sail-execution). The snapshot was generated from the earlier `f7e11ae` revision.

```sh
d=formal/native/reconciliation
sh "$d/sail_snapshot/test.sh"
sh "$d/register_audit/test.sh"
sh "$d/body_programs/test.sh"
sh "$d/register_programs/test.sh"
out=$(mktemp -d)
sh "$d/register_body.sh" --sail "$src/instrs64.sail" \
  --snapshot "$snapshot" --lean-bin "$LEAN_BIN" --out "$out/body" --controls
```

For the direct C observations add `--runtime "$runtime/lib" --gmp "$(brew --prefix gmp)"`, with the runtime checkout at `8217b279ef55b3c32e792b9683a75f2ce0cfad29`. Use the system Clang in PATH ahead of any Clang shipped with Lean. Each run needs a new output directory.

This standalone audit regenerates `RegisterBodyObserved.lean` and, with controls, `RegisterBodyControls.lean`. It recompiles and rechecks five modules, prints the axioms of 15 main facts and 14 changed-input theorems, and saves the reports in `body/lean/*.log` and `body/report.json`. It does not need a trajectory bundle.

The [source reader](sail_snapshot/src/main.mkt) stages the verified compressed model and checks the decompressed C before extracting its register declarations. The [audit driver](register_audit/src/main.mkt) constructs the proof inputs, checks the complete set of module logs and hashes the same canonical source bytes passed to the kernel planner. The [shell host](register_body.sh) runs gzip, Lean, `leanchecker` and the optional C compiler.

The [Makoto reader](body_programs/src/main.mkt) locates the [source intervals](body_programs/register-sections.json), generates the Lean record and applies the [controls](body_programs/register-edits.json) after the source pin checks. Its [report checker](body_programs/src/reports.mkt) checks the adapter loop and the axiom reports. The small test uses `jq` and synthetic bodies to check mutation counts, classification and rendering. Fourteen edits produce changed Lean computations with specific wrong results or failed width checks. They include reversing the X31 condition, moving an ordinary or default register target, changing subranges and changing the vector update length. Eighteen malformed or unsupported edits fail extraction. A consistent local renaming leaves both projections unchanged.

The host links the [optional C probe](register_body_probe.c) with the pinned model, runtime and existing adapter boot. The Makoto reader checks all eleven observed quantities. It observed MAX_VL 2048, CurrentVL 128, SVE and SME present, SM zero and SVE disabled at EL0. All 704 index, width and part combinations passed on concrete data across 128 scalar reads, 64 scalar writes, 160 vector reads, 192 vector part reads and 160 vector writes. An additional deliberately injected bit 128 survived a zero write. Only the generated C side runs in this probe.

## Scope and trust

The Python host authenticates the pinned inputs and invokes the native [register reader](register_programs/src/main.mkt). Its [C routine parser](register_programs/src/routine.mkt) and [typed interpreter](register_programs/src/execute.mkt) check helper structure, typed bindings, forward cleanup patterns and scratch operations. For the five C functions they check declarations, startup and shutdown order, resets and value dependencies for 60 distinct scratch globals. The Lean [interpreter](RegisterBody.lean) runs the extracted guards, branches, register maps, slices, extensions, width checks and update expressions. Proofs show success and the claimed result for valid requests.

The model assumes normal returns, initialized disjoint register and scratch storage, non-reentrant calls, exact small machine-integer conversions, and the mathematical contracts of Sail, C and GMP bit operations, copying and imports. It treats the vector feature queries as pure. The compiler, target ABI, Makoto extraction and printing, Python file and process handling, preprocessing and runtime implementations remain outside the Lean proofs. The probe samples those implementations. There is no proof here that the full instruction interpreter, exception paths or the two complete source revisions agree.
