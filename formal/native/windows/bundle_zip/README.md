# Windows release ZIPs

The [bundle writer](src/main.mkt) reads one private compiler generation,
the package lock, the verifier's JSON, and optional review and provider
inputs. The caller passes four file paths in order.

1. A JSON request gives `package`, `generation`, `signatures` and
   `destination` paths. Set `signatures` to the empty string to omit the
   subject and signatures. Set `provider` to a boolean indicating whether
   to include the provider lock. The `unix` boolean selects the same ZIP
   creator field as the producer's operating system.
2. The verification record supplies the exact `verify.json` bytes.
3. The review subject supplies `subject.json` when reviews are present.
4. The provider input supplies `provider.lock` when requested.

The destination is a new file in an existing directory. Keep the source
directories private during generation. The reader refuses symlinks and
nonregular files in the generation. Archive names use forward slashes.
The writer sorts the UTF-8 names, uses the DOS epoch and emits no comments.
A release may have up to 65,534 members and each member is limited to 1 GiB.
The complete archive must fit memory and the ZIP32 directory limits.

[flate2](../../../../libraries/flate2/src/flate_deflate.spec.mkt)
produces raw fixed-Huffman or stored DEFLATE blocks.
[The standard writer](../../../../std/zip_writer.spec.mkt) frames them
and rechecks the headers with the separate ZIP reader. Compression can
differ from zlib for the same member bytes. Attestation always covers the
original archive. Verify an earlier export as received and keep it intact.

Prepare `MAKOTO_DRIVER` as in the [portable controls](../README.md#portable-self-hosted-controls).
Run from the repository root with jq, shasum and unzip.

```sh
sh formal/native/windows/bundle_zip/test.sh
sh formal/native/windows/bundle_reader/test.sh
```

The [reference digests](reference.sha256) come from the previous writer
on a ten-member fixture that uses identical compression on both paths.
The tests compare the entire archive for both creator fields, check
the extracted members independently and repeat a multiblock export.
Signature and proof checks remain separate from ZIP production.
