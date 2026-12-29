# Image reader fixtures

All files here contain synthetic data. The shell regression decompresses
them into a private directory and passes the bytes to the reader. Nothing
in an image or a Lean module is executed. The compact JSON expectations
were checked with the preceding independent Python reader.

* `chain.gz` is a 537,368-byte Mach-O layout with synthetic function
  starts, nlist records, export trie, pointer slots, helpers and dyld
  streams. Its four selected functions contain repeated placeholder
  words. The code limit is 533,056 bytes. `module.gz` contains the same
  bytes in 132 little-endian Lean page literals and the three word lists.
  `mutations.json` lists the expected rejection for each of 28 file and
  five source edits.
* `slice.gz` is the 444,904-byte timing layout. It has its own entry,
  segment permissions and signed length. The two layouts satisfy the
  local structure checks and fail the retained whole-file identities.
* `short-module.gz` is an independent two-page input. Its first page
  starts with bytes 1 and 2 followed by zeros. The last page consists
  of bytes 3 and 0. Leading zeros in page literals are significant.
* `short.gz` signs 441,328 zero bytes under the slice executable size.
  `tail.gz` signs 130 zero pages followed by byte values 0 through 191
  under the chain executable size. Both use the single-entry v20400
  CodeDirectory layout, with one SHA-256 digest per page and four bytes
  of zero padding after the directory.

The production pin file contains eight chain digests followed by eight
slice digests in study order. Its own SHA-256 is embedded in the reader.
The regression deliberately supplies a changed pin file and checks that
the native reader rejects it.
