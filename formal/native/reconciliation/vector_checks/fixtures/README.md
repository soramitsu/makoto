# Grouped vector observations

All image fragments here are data. No fixture is a loadable program.

* `caller.gz` places 479 original instruction words in a zero-filled
  307,288-byte buffer. It retains the real gaps between the five grouped
  chain regions. The expected list of 12 moved addresses and digest of
  all 479 edited-word rejections came from the preceding Python reader.
* `accesses.json` contains the 146 accesses reported by the independent
  symbolic interpreter on this sparse caller. Each row gives the owner,
  instruction index, object, relative offset, size and write flag.
* `caller.json`, `selector.json` and `result.json` hold the 36 live
  observations of the external architecture tools. The replay compares
  the request digests separately from the answers. Run the matching
  `--controls` modes to repeat the symbolic and SLEIGH work.
* `before.gz`, `chain.gz` and `slices.gz` are 64 KiB synthetic layouts
  for the Rust control comparison. Each has an unchanged loop address
  at offset 0x1200 and a failure routine originally at 0x3440. Calls,
  address calculations, eight selfcheck.rs location records and three
  formatter targets use the AArch64 encodings. All other instruction
  words are placeholders. Both candidates move the failure path and
  strings by 0xf00. Only the slices layout moves constants by 0x4000.
  The corresponding JSON files give projected sections, symbols and
  fixups. The two report files came from the previous independent reader.

The synthetic layouts exercise structural comparison only. Checking the
actual image identities and ad hoc signatures requires the retained pair
of archives for each timing driver.
