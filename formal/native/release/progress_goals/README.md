# Release progress obligations

The Makoto generator emits a one-line JSON report followed by the exact Lean
source it hashes. The [execution-bounds checker](../progress_audit/README.md) binds the
observations to the linked image and checks both digests. It publishes a
report only after Lean and leanchecker accept the source.

Run these from the repository root with the checkout's Kamotsu on the
tool path. The first command only needs the package build, jq, xxd and
shasum. The image checks also need the Lean toolchain.

```sh
sh formal/native/release/progress_goals/test.sh
sh formal/native/release/control_bounds.sh --mode widths --image "$image" --core "$core" --out "$work/widths"
sh formal/native/release/control_bounds.sh --mode empty --image "$image" --core "$core" --out "$work/empty"
```

The fixtures preserve the original three width routines and Text constructor
from the release image with SHA-256
`7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d`.
Both generated modules and JSON reports matched the original files byte
for byte on that image. The width proof includes the attained 41-step
bound and the CBNZ self-edge counterexample. The constructor checks 1,023
iterations and a 7,207-instruction return bound.

## Compact prefix rank

The [execution-bounds checker](../progress_audit/README.md) binds the linked
`payload::get_prefix` body. Makoto visits the reachable combinations of
instruction address, compact shift index and byte class, rejects cycles
and computes the longest remaining path. The independent
[Lean program](../acyclic_progress_prefix.lean.inc) checks each transition
and the frozen-shift control. The rank is also replayed as part of the
composed reader proof.

The [prefix fixture](prefix.hex) is the 134-word body at address 35552 in
image `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`.
It has 303 reachable states and a bound of 131 instructions. Run the
standalone replay against a corresponding image, Core and fresh bounds.

```sh
release=formal/native/release
sh "$release/control_bounds.sh" --image "$image" --core "$core" --out "$work/bounds"
sh "$release/control_bounds.sh" --mode prefix --image "$image" --core "$core" \
    --control "$work/bounds" --out "$work/prefix"
```

## Finite execution bounds

The `local` and `transitive` modes decode every instruction in the supplied
text section. They use `std::graph::finite_costs` to exclude cycles and any
entry that can reach a cycle. They then keep only the instructions reached
from a finite entry. A conditional branch takes the larger successor cost.
An internal call in a transitive proof pays for both the callee and the
continuation, even when they point to the same instruction. Local proofs
charge one instruction for a returning call and end at a tail transfer.

Lean checks the balanced table against its instruction decoder, the
entry costs and a self-branch counterexample. The frame-open observer
reconstructs the transitive table independently from the image with a
[separate decoder and fixed-point traversal](../progress_audit/src/reference.mkt).

```sh
sh formal/native/release/control_bounds.sh --image "$image" --core "$core" --out "$work/bounds"
sh formal/native/release/control_bounds.sh --image "$image" --core "$core" --out "$work/replay" --replay "$work/bounds/bounds.json"
```

On the image with SHA-256
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
the local proof uses 4,633 instruction rows for 99 entries, including 98
Core functions. The transitive proof uses 1,264 rows for 46 entries,
including 45 Core functions. Both generated sources and compiled Lean
modules matched the independent originals byte for byte. The report also
fingerprints the Makoto generator and its template.
