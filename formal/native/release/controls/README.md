# Release mutation controls

Run these from `formal/native/release` with the matching Makoto and Lean toolchains on `PATH`. The image and Core must come from the same release.

```sh
./controls.sh crc "$image" --core "$core"
./controls.sh scalar --image "$image" --core "$core"
./controls.sh frame "$image" "$core" "$work/frame"
./controls.sh progress "$image" "$core" "$work/progress"
./controls.sh container "$image" "$core"
./controls.sh forward "$image" "$core"
./controls.sh memory "$image" "$core"
./controls.sh checksum "$image" "$core"
```

The [linked driver](../controls.sh) runs all mutation groups. Makoto reads
the [case inventory](cases.json), maps Core declarations to linked code,
changes the specified ARM64 words and checks the complete ordered results.
The container and memory groups send the selected bytes to independent
native interpreters. Every container control must first lift the original.
The domain controls also check the specific reason for each rejection.

Frame, progress and scalar controls use Python 3.12 for the independent
[ARM and Core symbolic executions](../../core_verify.py). The interpreter
receives both images and the function ID. Makoto selects the assignments,
step bounds, expected verdicts and term projections. Lean and leanchecker
replay each witness before the driver publishes the frame receipt.

These are revision-specific controls. The optional Core argument selects the CRC wrapper from the retained ABI entry table. Without it, the command uses the original `_mk_fn70` symbol. The scalar, memory and container cases retain their historical instruction sites. An image with other encodings may fail before the corresponding mutation can be tested.

Run `./controls/test.sh` for the standalone cases, including invalid observer ranges, changed progress bounds, unexpected memories and reordered frame receipts. Add `"$image" "$core"` to check the signed image with SHA-256 `7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d`. That test compares the two domain reports and four witness sources, checks the CRC dispatch, and confirms that the three stale historical layouts are rejected.

## Length, Text, UTF-8 and CRC16

The [word cases](word_cases.json) use offsets from retained Core entries
and the CRC constant table. Each change starts from the untouched file.
Makoto checks the section and function bounds, edits the bytes and checks
the complete ordered rejection report. The linked driver runs the independent lifts
on the original before testing any changes. The writer boundary case must
reach an arithmetic counterexample in Lean. The last CRC case changes
128 table entries together and must reach the reduction or transition check.

Use matching inputs from the same compiler revision. These commands select
the checked layout. Text, UTF-8 and CRC16 also accept `--release` for their
optimized layouts.

```sh
./controls.sh length_read "$checked" "$core"
./controls.sh length_write "$checked" "$core"
./controls.sh text_object "$checked" "$core"
./controls.sh utf8 "$checked" "$core"
./controls.sh crc16 "$checked" "$core"
./controls.sh text_object "$image" "$core" --release
./controls.sh utf8 "$image" "$core" --release
./controls.sh crc16 "$image" "$core" --release
```

Run `./controls/word_tests.sh` to check report handling with synthetic
diagnostics. Add `"$checked" "$image"` to compare whole-file hashes
and labels for all 164 edits to the original drivers. The
[fixture](word_fixtures.json) identifies both images by SHA-256 and
records the measured addresses. Each expected digest covers the ordered
lines of lowercase file SHA-256, one space, the case label and LF.
This comparison can run independently of proof replay.

On these files both CRC16 modes and optimized Text pass the original
checks and reject all 59 changes. The checked length readers, writers
and Text controls hit incompatible original instructions. The former
drivers counted some of these as rejections. Both UTF-8 modes stop in
the original validator, as before. Reproduction of these five complete
runs needs their original linked layouts.

For the memory cases, use [the Darwin memory check](../copy_paths/README.md#darwin-memory-domains)
on the unmodified library first. The original control inventory checks
absolute branch encodings. The retained `2b1150f4` image stops at
`0x87e0`, and the `7d46fe7a` image stops at `0x8b40`. For the former
image, an isolated comparison updated only the two original BL words
in the local case data to 2483030929 and 2483030561. All six rejections
then matched, including the altered Text source register rejected by
Lean and the wrong padding address rejected by the Makoto checker.
The checked-in inventory still requires its original layout.
