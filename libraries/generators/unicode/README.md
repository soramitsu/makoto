# Generate Unicode tables

The [Makoto generator](src/main.mkt) writes the character tables in
[`ue_tables.mkt`](../../serde_urlencoded/src/ue_tables.mkt): the flags that
Rust's `Debug` and `to_lowercase` need, and the simple lowercase mappings. It
reads that source on standard input and writes it back with the region between
the markers replaced. A source without exactly one region produces no output.

The tables come from four files of the Unicode Character Database, version
17.0.0. The generator checks their SHA-256 digests and refuses any other
version. Download them into an empty directory named by `UCD`.

```sh
for name in UnicodeData DerivedCoreProperties PropList SpecialCasing; do
    curl -fsS --proto '=https' -o "$UCD/$name.txt" \
        "https://www.unicode.org/Public/17.0.0/ucd/$name.txt"
done
```

Run these commands from the repository root with the
[self-hosted tools](../../../toolchain/README.md#start-without-rust) and a
writable scratch directory in `WORK`.

```sh
src=libraries/generators/unicode
target/toolchain/makoto-package build "$src" > "$WORK/unicode.c"
cc -std=c11 -O1 "$WORK/unicode.c" -o "$WORK/unicode"
sh "$src/test.sh" "$WORK/unicode" libraries/serde_urlencoded "$UCD"
"$WORK/unicode" "$UCD/UnicodeData.txt" "$UCD/DerivedCoreProperties.txt" \
    "$UCD/PropList.txt" "$UCD/SpecialCasing.txt" \
    < libraries/serde_urlencoded/src/ue_tables.mkt > "$WORK/ue_tables.mkt"
```

The generator also checks what the package's own code assumes: the fixed
`White_Space` list, the ASCII mappings, and U+0130 as the only character with
a longer lowercase form in every context. The test compares the tables with
the digest of the retired Python generator's output, which was decoded from
the Rust 1.99.1 standard library.
