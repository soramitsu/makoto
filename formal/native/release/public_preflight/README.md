# Public string encoder preflight

The native checker lifts the 41 preflight instructions of the Darwin ARM64
public string encoder. It checks the private stack saves and both refusal
exits, the loads of the stored text length and destination capacity, and
the first output pointer load on success. The size comparison uses a
66-bit sum to avoid wrapping at the end of the address space.

Run the archive-independent check from the repository root with Kamotsu
built from this checkout.

```sh
sh formal/native/release/public_preflight/test.sh
```

`encoder.hex` contains the first 165 little-endian words of the export at
address 2368 in the `native_string` library with SHA-256
`c431a843820e96c2e9c6147c4b14b78d37fd876c9ac8b549923c6f56dc6dabf5`.
`layout.json` retains the two function names, layout variants and prepared
Text fields used by the checker. The fixture checks the symbolic operations,
branch costs, Core selectors, receipt and theorem envelope. It does not
run the Core functions or prove the generated proposition.

The prepared-frame observer also uses `mask WORD`, where `WORD` is a file
containing an unsigned decimal ARM64 instruction. It decodes the logical
immediate with [the standard library](../../../../std/arm64_encoding.spec.mkt).
The caller checks the AND or ORR opcode. Reserved encodings are rejected.

## Replay with the real library

Build the library using [the public example](../../../../examples/norito/native_string/README.md).
Use the same compiler and package for the Core, with the matching Kamotsu,
Lean toolchain and proof-worker dependencies on the path.

```sh
out=target/norito-string-public
target/makoto/bin/makotoc emit-core examples/norito/native_string >"$out/library.core.json"
KAMOTSU=target/makoto/bin/kamotsu sh formal/native/release/public_library.sh \
  --preflight-only --image "$out/libnorito_string.dylib" --core "$out/library.core.json" \
  --out "$out/preflight"
```

The image reader supplies the export and symbol ranges. Makoto selects
`frame::payload_start`, `payload::varint_width` and the `Compact` tag from
the actual Core, traverses both sides of each branch and emits the claim.
The independent Core evaluator supplies the typed source terms and applies
the emitted operations. Makoto renders `Prepared.lean` with the axiom audit.
The proof worker runs Lean and leanchecker, then independently checks the
DIMACS formula and LRAT refutation.

With Norito revision `c028c79` from `libraries/sources.toml` the longest
successful and capacity or length refusal paths each took 77 instructions.
The alignment refusal took four. This checks the guard only. The full
`public_library.sh` command requires its separately reviewed Core digest,
all frame paths, CRC checks and mutation controls. The current example
Core differs from that historical pin.

## Timed benchmark guards

The same checker also handles the timed adapter's checked and release
ABIs. Capacity arrives in a register. A direct refusal goes to the seal
code without writing the failure flag again. The checker captures the
earlier conditional set and requires this flag to be one on that edge.
The independent worker uses the same source evaluator and Lean and LRAT
checks as the public library path.

```sh
sh formal/native/prepared.sh --image "$checked" --core "$core" --output "$work/checked"
sh formal/native/prepared.sh --release --image "$release" --core "$core" --output "$work/release"
sh formal/native/prepared.sh --mutations --image "$checked" --core "$core"
sh formal/native/prepared.sh --release --mutations --image "$release" --core "$core"
```

For replay set `MAKOTO_CORE_REPLAY_DIR` to the prior proof directory
before invoking the corresponding output command. The adapter accepts
a retained refutation only for the identical regenerated DIMACS formula.

The fixtures stop at the last required instruction of the refusal block.
They came from the typed String benchmark using Norito `c028c79` and
consumer Core `sha256:a458134aa8c2ebd7c35e177a637ef572c1c6de45cba82cf8e6b61cbc32e89c72`.

| Fixture | Checked instructions | Successful or short path | Alignment refusal |
| --- | ---: | ---: | ---: |
| `checked.hex` | 53 | 89 | 35 |
| `release.hex` | 52 | 88 | 34 |

The release library has SHA-256
`e1a2f6342c4d04afa980c3a910c505b98f35d8e7f1e99138b9d3667f5ac53cb5`.
The checked library has SHA-256
`eb832b4bc5094d112a2e9c85ccdc7c015d36aeb0ad04d14c9842a3582d4fc27d`.
For this checked build the default Clang optimizer inlined the prefix
call, changing the instruction layout. Recompile the checked adapter's
unchanged generated C with the following invocation to retain the call.

```sh
cc -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -D_FORTIFY_SOURCE=0 \
    -mllvm -inline-threshold=160 -c bridge.c -o bridge.o
cc -dynamiclib -Wl,-no_fixup_chains -Wl,-install_name,@rpath/libnorito_onecall.dylib \
    -o libnorito_onecall.dylib bridge.o
```

The checked profile continues to refuse a build with the inlined call.
