# Indexed stores and saved return addresses

The [tag reader](../slot_stack/README.md) and [prefix observer](../prefix_slots.sh)
bind the linked Core entries and collect the register, branch and store
observations. Makoto checks the
observed store sites, generates the Lean proofs and emits the inventories.
Lean replays both against the same direct stack model as the other saved
return address checks.

Use a Kamotsu from this checkout and the Lean toolchain pinned by
`formal/lean`. From the repository root run

```sh
SLOT_CHECK_LEAN=1 formal/native/release/slot_paths/test.sh
sh formal/native/release/prefix_entries/test.sh
sh formal/native/release/link_slot_memory.sh "$IMAGE" "$DIRECT"
sh formal/native/release/link_slot_memory.sh --tag-slots "$CORE" "$DIRECT" "$IMAGE" "$TAGS"
sh formal/native/release/prefix_slots.sh "$IMAGE" "$CORE" "$DIRECT" "$PREFIXES"
```

The fixture script accepts an optional prebuilt checker. It compares the
case list, two generated proof modules and both receipts with the original
linked run. It rejects 26 altered tag observations and 26 altered prefix
observations. Set `SLOT_CHECK_LEAN=1` to check the generated proofs as
well. The image commands regenerate the observations, including the
separate ABI and instruction checks. Use a direct proof from the same image.

The [entry checker](../prefix_entries) resolves all three selections
against the same linked range table. It combines byte offsets from the
field, preflight, width, tail and copy walks and proposes store sites
with `std::arm64_store`. The separate `slot_paths` decoder validates the
sites before Lean replay. The receipt binds the compiled source, image,
Core and each absolute store address. The fixture also exercises a
second import stub for the same copy function.

`slot_paths cases` supplies the 576 combinations for the independent
[caller interpreter](../../checked_calls/src/machine.mkt). `slot_paths tags OBS MODEL THEOREM`
checks the visited instructions and the list of stores for each case
against the actual indexed stores in each body.

| Entry | Cases | Store sites |
| --- | ---: | ---: |
| `payload::put_tagged` | 36 | 1 |
| `payload::write_option` | 72 | 2 |
| `payload::write_result` | 36 | 1 |
| `encoder::write_option` | 288 | 2 |
| `encoder::write_result` | 144 | 1 |

`slot_paths prefixes OBS LENGTHS MODEL` checks 48 field backpatch cases,
11 span length encodings and four Text encodings. The fixed Text path
has four immediate stores. Span and Text also cover both the empty and
the nonempty tail copy. Each of the three routines has one unreachable
indirect store, leaving 12 reached sites among the 15 in the linked image.
