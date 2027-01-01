# Generate HTTP/2 header tables

The [Makoto generator](src/main.mkt) writes the Huffman tables in
[`huffman.mkt`](../../h2/src/huffman.mkt) and the static header table in
[`hpack.mkt`](../../h2/src/hpack.mkt). It reads one of those sources on
standard input and writes it back with the region between the markers
replaced. A source without exactly one region produces no output.

Run these commands from the repository root with the
[self-hosted tools](../../../toolchain/README.md#start-without-rust) and a
writable scratch directory in `WORK`.

```sh
src=libraries/generators/h2
target/toolchain/makoto-package build "$src" > "$WORK/h2.c"
cc -std=c11 -O1 "$WORK/h2.c" -o "$WORK/h2"
sh "$src/test.sh" "$WORK/h2" libraries/h2
"$WORK/h2" huffman < libraries/h2/src/huffman.mkt > "$WORK/huffman.mkt"
"$WORK/h2" static < libraries/h2/src/hpack.mkt > "$WORK/hpack.mkt"
```

The inputs are the 257 code lengths of RFC 7541 Appendix B and the 61 fields
of Appendix A. The generator derives the canonical codes and refuses an
incomplete code. The test compares the tables with the digests of the retired
Python generator's output. The [conformance suite](../../h2/conformance)
still checks the package against its own transcription of both appendices.
