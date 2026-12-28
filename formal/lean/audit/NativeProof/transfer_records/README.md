# Direct transfer records

The [installer and reader](src/main.mkt) uses eleven [C anchors](anchors.json)
on top of the [plain search observer](../plain_search/README.md).
It brackets four assignments, records two release sites and two
search boundaries, and wraps the library calls with scoped macros.
Two shared assignment spellings must occur in the direct table section.
Removing every marked line must recover the input C verbatim.

Run from NativeProof with a Kamotsu built from the current checkout.

```sh
bash transfer_records/test.sh "$history"
python3 -B arena_capture.py --transfer --history "$history"
python3 -B arena_capture.py --transfer --history "$history" --sanitize
```

Without the history the smoke test checks framing, integer limits,
the rewritten harness and refusals. With the history it also checks
the two translation units against their reviewed hashes. The five
changed C cases preserve final results. They alter a copy source, a
move source, either endpoint of an empty shift, or the shift length.
The extra 48 bytes in the last case must fit in the spare bucket
capacity before compiling the control.

The `records` command reads a file of already framed search, release and
transfer observations. It requires canonical unsigned decimal operands
and lowercase hex for both images, with a single dash for an empty
image. Each 24-byte field becomes an unsigned little-endian decimal
integer. The full 192 bits survive the JSON round trip. The independent
[transfer replay](../transfer_events/README.md) checks the operations,
byte images and allocation lifetimes.
