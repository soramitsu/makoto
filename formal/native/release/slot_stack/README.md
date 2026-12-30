# Linked stack and call evidence

Use the [register and memory commands](../link_marks/README.md) with
the same linked image, Core and Lean installation throughout a replay.
Use a separate output directory for each stage.

```sh
sh formal/native/release/slot_stack/test.sh
sh formal/native/release/link_slot_memory.sh --models-only "$work/models"
```

The fixture exercises the protocol with synthetic observations. It needs
no release archive. The model command compiles Flow, the guard model, the
link register and the saved-slot model for other proofs that depend on
them. The direct stage runs those same compilations, regenerates the
linked function table and stack depths and checks 19 batches on the
qualified image.

The [Makoto reader](src/main.mkt) walks each Core parameter list. It
keeps ghost parameters, uses the slice convention and measures closed
types with [the 64-bit ABI layout reader](../../../../std/core_abi.spec.mkt).
An unsupported parameter stops register placement. An unsupported return
type stops the run. The checker matches the private formatter to a
function outside the Core entry table.

The [indexed writer adapter](src/tags.mkt) looks up each bound address,
extracts little-endian instruction words and collects visited PCs and
events from the independent [caller interpreter](../../checked_calls).
See [the indexed-store proof](../slot_paths/README.md) for the five
routines and refusal controls.

The [scalar selector](src/scalar.mkt) resolves a requested set of
qualified function names in retained ABI order. `scalar-entries CORE
RANGES NAMES IMAGE` returns each name, Core ordinal, PC and half-open file
range. `scalar-stores BASE BODY` reads a decimal base address and the
little-endian body, then proposes indirect store PCs with
`std::arm64_store`. The separate symbolic interpreter supplies actual
visits and writes to the [scalar checker](../slot_claims/README.md).

Before publishing a receipt the checker compares the proposed sources
with the compiled files. The joint call proof repeats this check for
every imported source and requires exact agreement with the individual
call receipt and no outstanding fixed-size arguments. Lean and
`leanchecker` establish the claims for the observed modules. The
[package inventory](../slot_package/README.md) joins these results with
the other saved-byte proof families.
