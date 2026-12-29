# Sail compiler input preflight

The newer Arm source cannot use the unmodified Sail 0.17.1 library
for the default C build. Its [interface.sail](https://github.com/rems-project/sail-arm/blob/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a/src/interface.sail#L41-L45)
unconditionally includes `concurrency_interface/translation.sail` and
[instantiates two translation outcomes](https://github.com/rems-project/sail-arm/blob/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a/src/interface.sail#L146-L154).
That file is absent from the [0.17.1 source archive](https://github.com/rems-project/sail/releases/tag/0.17.1).
[Sail 0.19 supplies both declarations](https://github.com/rems-project/sail/blob/7ac8131a08d46be253625755d5a985be6920e876/lib/concurrency_interface/translation.sail).
The [matched build](regenerated-sail.md) type checked the newer
revision with Sail 0.19, generated C using its unmodified Makefile
command and [ran the emulator](regenerated-run.md) with the 0.19 runtime.
This preflight tests the inputs separately.

[The Makoto reader](sail_preflight/src/main.mkt) uses [arm_sources](arm_sources/src/main.mkt)
to verify the two Makefiles and
each ordered list of 22 source inputs. It expands the default
`c/armv9.c` rule as text. It reads the two authenticated release archives
in memory and checks 17 direct includes naming 15 distinct files per Arm
revision. Each cell below counts missing direct library files.

| Arm source | Sail 0.17.1 | Sail 0.19 |
| --- | ---: | ---: |
| [Earlier snapshot input](https://github.com/rems-project/sail-arm/tree/f7e11ae2622b099bfe5211aa7c37e38b9a653afb/arm-v9.4-a) | 0 | 0 |
| [Later instruction source](https://github.com/rems-project/sail-arm/tree/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a) | 1 | 0 |

The missing file is an expected finding. Success means the preflight
reproduced that matrix. A zero cell only establishes direct file
availability in that archive. It leaves transitive dependencies and the
installed compiler's search path open.

## Which sources agree

The source order differs, and ten of the 22 files changed. The reader
compares the complete text of 1,036 numbered A64 decoder clauses in
order, including guards. It checks the 62 reached decoder bodies and
35 reached execution bodies against the Sail digests in the pinned
[observations](decode-bodies.md). For each of 971 archived sites it
requires the numbered clause to name the decoder and the decoder body
to contain exactly the expected distinct execution routine name. Both
revisions give identical clauses and reached bodies. This textual
comparison relies on the archived reachability inventory. It does not
interpret control flow or establish the effects of altered helpers.
The [branch-state discrepancy](branch-helpers.md) remains.

The `helper_sha256` field records 37 identical spans. They cover
20 memory helpers, nine condition, register and arithmetic functions,
`Extend`, four prelude functions and three overloads. This includes
both `AArch64_MemSingle_*__1` bodies. Below that boundary, the later
`AArch64_TranslateAddress` adds `start_translation(tsi)` before
`AArch64_FullTranslate` and `end_translation(result)` afterwards.
The report stores both translation body digests. The [prefix proof](branch-operands.md#agreement-at-every-prefix)
uses flat memory and omits these announcements. Identical function
text alone gives no guarantee for different callees or type environments.

Thirteen controls change data after authentication. They reorder the source
list, perturb a guarded clause, alter each kind of reached body, change
a site's execution tag, remove the translation library entry and present
the newer library inventory as the older one. Four edit the pair flag, extension,
alignment slice and overload order. Two delete the individual translation
announcements. Each must fail for its expected reason.

## Local replay

Use a Kamotsu built from this checkout, a POSIX shell and bzip2.
The [driver](sail_preflight.sh) needs the two
directories above, the compressed source releases listed below and
`arm64/observations.json` from the [correspondence archive](decode-bodies.md).
The driver never runs Git, Make, Sail or code from its inputs and makes
no network requests. Makoto authenticates the compressed bytes before
bzip2 reads private copies. It checks the expanded tar digests again
before reading any headers. The driver writes one new report, or prints
it on standard output if `--out` is omitted. Set `ARM_SOURCES` and
`SAIL_PREFLIGHT` to use previously built executables.

If working from an existing local Sail-Arm clone, these commands prepare
the two revisions without modifying the checkout. Set `armrepo` to the
clone containing both commits and `releases` to the directory containing
the two local source archives.

```sh
work=$(mktemp -d)
mkdir "$work/old" "$work/new"
git -C "$armrepo" archive f7e11ae2622b099bfe5211aa7c37e38b9a653afb \
  arm-v9.4-a/Makefile arm-v9.4-a/src | tar -xf - -C "$work/old"
git -C "$armrepo" archive 329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8 \
  arm-v9.4-a/Makefile arm-v9.4-a/src | tar -xf - -C "$work/new"
old="$work/old/arm-v9.4-a"
new="$work/new/arm-v9.4-a"
bundle=target/services-02/qualification-field-20261220
sh formal/native/reconciliation/sail_preflight.sh \
  --old "$old" --new "$new" --sail-0171 "$releases/sail-0.17.1.tbz" \
  --sail-019 "$releases/sail-0.19.tbz" --bundle "$bundle" \
  --out "$work/sail-preflight.json"
shasum -a 256 "$work/sail-preflight.json"
```

Both `--old` and `--new` also accept the corresponding `src` directory
if its parent has the pinned Makefile. The compressed archive digests
come from the opam records for
[0.17.1](https://github.com/ocaml/opam-repository/blob/master/packages/sail/sail.0.17.1/opam)
and [0.19](https://github.com/ocaml/opam-repository/blob/master/packages/sail/sail.0.19/opam).

| Input or result | SHA-256 |
| --- | --- |
| [sail-0.17.1.tbz](https://github.com/rems-project/sail/releases/download/0.17.1/sail-0.17.1.tbz) | `11463fe0bb4a494dab408598d37e7a065ffab348753e3134e964edb56da896a2` |
| [sail-0.19.tbz](https://github.com/rems-project/sail/releases/download/0.19/sail-0.19.tbz) | `5458e69ac0a5d9f52738d1946509c501897f5487accb9610b1f20c30305d23e0` |
| Earlier ordered inputs | `f64aeea7fa0b91f53aa31aae28b3ec9496e816a3a5b1159c61dddb54cd445f26` |
| Later ordered inputs | `608b5c63ec23966e0a2cdfa6627ecd3b6b174800907563c7627322409203d196` |
| observations.json | `e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de` |
| sail-preflight.json | `953c376f131162e16864d56aae0316243eacc91b681ce9af9d9d9bcee56ba8de` |

The ordered digest covers the compact JSON list of path and source
SHA-256 pairs in the default command order. Each revision's expanded
commands are in the report under `arm.old.commands` or `arm.new.commands`.
The two lists were compared with their respective `make -n` results.
For the separate C build, follow the [generation recipe](regenerated-sail.md#build-inputs).
The packet contains both the completed build log and the emitted C.

## Local controls

Run `sh formal/native/reconciliation/sail_preflight/test.sh` with jq
and shasum. An optional first argument selects the preflight executable.
The tests compare a complete set of helper declarations and change
individual overloads, bodies, translation calls and archive inputs.
Set `INSTRS64` to the absolute path to either pinned instruction source to
check the clause digest, function hashes, site counts and handler routes.

The [site fixture](sail_preflight/sites.json) pairs 62 actual decoder
hashes with the 35 execution hashes in [target order](decode_programs/targets.json).
The test expands them into 971 synthetic sites. The `reached` and
`controls` modes read these supplied observations. The full preflight
enforces the published observation digest and rejects the synthetic file.
