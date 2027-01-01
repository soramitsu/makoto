# Base64 release conformance

Run from the repository root with Python 3.11 or newer, native build tools
and the [pinned Base64 checkout](../../README.md) available.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
python3 -B libraries/conformance/base64/compare.py --kamotsu target/makoto/bin/kamotsu
```

The runner copies the compiler with its `libexec` directory, exports the pinned `--export-release base64`
sources, and builds both checked native clients in a temporary directory
with Lean hidden and the proof cache disabled. It leaves the upstream
checkout and its locks untouched.

The [0.2 client](client/src/main.mkt) checks the standard padded and
URL-safe unpadded alphabets against Python's standard library. Re-encoding
each decoded message checks the alphabet, padding and unused bits. The
runner compares the returned length or refusal and every byte of the
1,026-byte buffer, including the unused suffix and bytes on both sides
of the borrowed slice. On refusal the entire buffer must stay unchanged.

The 306,305 cases exercise every one- and two-byte message, all 256
substitutions at each position in six encodings, input lengths from zero
through 1,024, malformed padding and random bytes. They include 23,062
invalid strings and 7,166 undersized buffers.

The [0.1 client](sizes/src/main.mkt) checks 90,214 `encoded_len` results
against unbounded integer arithmetic. It tests both sides of each profile's
64-bit overflow boundary without allocating a buffer of the requested size.
