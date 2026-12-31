# Stored Core compatibility

Run `PATH=/usr/bin:/bin sh toolchain/core/check.sh target/toolchain` after
[bootstrapping](../README.md#start-without-rust). Set `SANITIZE=1` to run
the generated C with the address and undefined behavior sanitizers.
The seed and checked compiler each run both profiles.

## Stored 0.1 programs

This checks the stored-program half of S2-22 in [Core §6.1](../../kotowari/03-core.md).
The seven example images in [golden](../../crates/makoto-core/tests/golden)
came from the 0.1 compiler at `69633f3`. Norito came from `90a2dd10` with
the release export's added `sha2::compress` examples. Keep these images
and [digests](../../crates/makoto-core/tests/golden/digests.txt) independent
of the reader under test.

To work with one image from the repository root, run

```sh
work=$(mktemp -d)
sh toolchain/core/build.sh target/toolchain/makoto-checked "$work/core"
image=crates/makoto-core/tests/golden/norito.core.json
"$work/core" encode "$image" > "$work/rebuilt"
cmp "$image" "$work/rebuilt"
"$work/core" check "$image"
```

`encode` decodes a supported program and writes canonical JSON with one
trailing LF. `check` also demands exact byte equality, computes the Core
digest over each representation and prints the common digest. The LF is
excluded and the domain prefix is `makoto.core.v1` followed by a zero byte.
The suite compares the ordered list of eight digests with an independent
host SHA-256 calculation and the stored list.

[Declarations](declarations.mkt), [execution](execution.mkt) and
[specifications](specs.mkt) describe the forms in these images.
[The reader](program.mkt) stores numeric fields, case ordinals, lengths
and decoded strings. The writer reconstructs each record using its declared
field order. These two commands refuse later profile extensions, even
explicit defaults. Input files are limited to 16 MiB in both profiles.

## Core 0.2 values

The extended commands take a type name before the file. With the
executable and image above, try

```sh
"$work/core" check-02 Program "$image"
printf '%s\n' '{"Variant":[2,1,[]]}' > "$work/term"
"$work/core" encode-02 SpecKind "$work/term"
"$work/core" added-02 SpecKind "$work/term"
```

`encode-02` accepts explicit or omitted defaults. It re-reads the
canonical bytes and checks both typed equality and stable encoding.
Here it emits `{"Variant":[2,1]}`. The empty payload disappears, so
`added-02` prints `false`. It classifies the outer node of an `Effect`,
`Intrinsic`, `StmtKind`, `Rvalue`, `Proj` or `SpecKind`. A nested 0.2
operand does not change the classification of its parent.
`check-02` also requires the original bytes to be canonical with one
LF. Both profiles must give the same digest for each stored program.

The [0.2 checks](services-check.sh) use literal examples, a pinned
Unicode program digest and the independent S1 inventories for
[host](../../formal/lean/audit/S1/inventory/hosts/rules.json) and
[heap and synchronization](../../formal/lean/audit/S1/inventory/rules/intrinsics.json)
operations. [Makoto tests](main.mkt) also cover payload access,
[effect sets](effects.mkt) and signed and unsigned 128-bit constants.

This checks the wire format. It cannot validate the semantics of a program,
derive a program from source or establish a proof. The independent
[source-lowering check](../../crates/kamotsu/tests/core_golden.rs) and
[rule comparison](../../crates/ukehi/tests/rules_v2.rs) still consume
the same fixtures.
