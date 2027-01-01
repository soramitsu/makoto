# Source proofs for language 0.2 libraries

Use a trusted pin and the original source directories. The command reads no
statement dump, witness, or model trace. It requires no Rust, Lean or Python
at verification time.

```sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-model-v1 "$d/model_sample" "$d/model_sample.pin"
target/toolchain/makoto-derive source-model-v1 "$d/model-closure/norito" "$d/norito-modern.pin"
```

The first example has 11 obligations. The second uses a language 0.2
root and two language 0.1 dependencies. The three manifests and source
directories match the following entries of `libraries/sources.toml`.
Their original licenses are included. Historical proof scripts are not
inputs to this renderer.

| Package | Revision |
| --- | --- |
| norito | c028c79acb047df3227f399d01896698bd2c9127 |
| sha2 | d3277a3caff94e7aec624b071895c2e5054f87a3 |
| simdutf8 | 09845600b07faa44e04d6ef9d793fef046bf02f1 |

## Identity and checks

The pin is one LF-terminated line with exactly six space-separated fields.
After `makoto-source-model/1 archive-coverage-v153`, it contains three
lower-case SHA-256 digests with the literal prefix `sha256:` and a positive
canonical decimal count. The three digests bind the resolver's complete
source log, the ordinary formula archive and the published formula archive
in that order. Both archives use the same definition bytes and ordered
NUL-delimited pairs of obligation identifiers and propositions. Install
the pin through an authenticated channel independent of the package.

The ordinary form has no extra model assumptions. The second form
reconstructs the reviewed model's extra binders and premises from the
same source rendering. Symbolic calls retain argument order, return
values and mutable results for each return path. The supported closed
tests derive list values by bounded evaluation of the generated
definitions or by following writes with independently established absent
results. Earlier assertion propositions are excluded from that evaluation.

Every changed pair must pass a structural weakening check. It checks
that all original binder types, assumptions in order and the conclusion
survive simultaneous fresh renaming. Only additional hypotheses and
fresh declarations may be introduced. The proof pass checks the complete
ordinary archive with the existing `archive-coverage-v153` rules. This
establishes the published statements without relying on any additional
model assumption.

For Norito the ordinary form has 12,271,259 bytes. The published form
has 12,334,856 bytes. All 2,852 published identifiers and rules-2 goal
digests match the native coverage report in order. Twelve formulas
differ between the two forms. Two include the symbolic callee expansion
in `encoder::seal`. Five each contain projected local values from
`frame::invalid_output_is_atomic` and
`sha256::schema_digest_block_boundaries`.

## Scope

The pin authenticates the exact source bytes including the model
annotations. Independent recalculation of each annotation's canonical
Core closure digest remains outside this profile. The verifier assumes
the renderer and host implement the stated semantics. The supported
source subset has a flat dependency list, limited expression forms and
finite work buffers. An unsupported inventory, mismatched pin, or open
proof rejects the package. Historical language 0.1 profiles remain
unchanged. Checking the compiler's executable, reproducing serialized
production witnesses and issuing a signed release are separate tasks.
