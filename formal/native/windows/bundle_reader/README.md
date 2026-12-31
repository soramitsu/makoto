# Windows release ZIP reader

The [reader](src/main.mkt) takes the original ZIP bytes, checks the two
sets of headers with `std::zip`, restores central-directory order and
validates each stored or raw DEFLATE stream. It checks the exact input and
output lengths, CRC-32 and member path, then returns the ordered names,
uncompressed lengths and SHA-256 digests. It accepts ZIP32 with at most
one GiB of input and one GiB of total expanded data. No archive member
name becomes a filesystem path.

The [review host](../release_bundle.sh) reads every member independently
with `unzip`. The two readers must agree on the names, lengths and digests
before the [review checker](../review_policy/src/bundles.mkt) inspects
the member bytes. The workflow separately verifies each Ed25519 signature
and authenticates the original archive.

Prepare `MAKOTO_DRIVER` as in the [portable controls](../README.md#portable-self-hosted-controls).
Run from the repository root with jq, unzip, xxd and shasum on PATH.

```sh
sh formal/native/windows/bundle_reader/test.sh
sh formal/native/windows/bundle_zip/test.sh
```

The [independent ZIP fixture](fixture.hex) was made with Python's ZIP
writer. Its [manifest](fixture.json) includes a stored CRLF record, a
131,088-byte repeated binary pattern, a UTF-8 name and an empty stream.
The tests change both headers, member names, payloads and the directory.
Earlier archives remain verifiable without recompression.
