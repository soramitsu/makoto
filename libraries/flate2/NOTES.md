# flate2: gzip and DEFLATE for Makoto 0.2

Status (2026-12-31): `check` passes with nothing open (45 functions, 1145 obligations,
31 examples); `test --native` passes (34 tests and examples, all agree natively); the
conformance run against models of zlib and Python's gzip passes (counts below).

Replaces the part of Rust `flate2` that Niue Pay uses: `niue-core/src/native_fee_status_http.rs`
answers one route (the public fee-status projection) with an optional gzip body,
`GzEncoder::new(Vec::new(), Compression::fast())` over the JSON bytes, chosen by
`negotiate` from Accept-Encoding. Its test requires the gzip body to round-trip and to be
smaller than the JSON (`wire.len() < decoded.len()`).

Modules:

- `flate_crc`: table-driven CRC-32 (ISO-HDLC, as zlib/gzip; check value `crc32("123456789")
  = 0xcbf43926`, an `admits` example evaluated by `test --native`). From 8 KiB of input on it
  makes seven more tables on the stack and takes eight bytes per step.
- `flate_deflate`: RFC 1951 compression. Input is cut into blocks of at most 65,535 bytes.
  Each block is first encoded with the fixed Huffman code (RFC 1951 §3.2.6) using a greedy
  LZ77 matcher with hash chains (32,768 heads, 32,768 links, window 32 KiB, matches 3..258,
  `chain` candidates per position); if that encoding would end later than a stored block
  (§3.2.4) would, the writer is rewound and the block is stored. `chain = 0` stores every
  block. No dynamic-Huffman encoder and no lazy matching. The gzip encoder (`gzip`,
  `gzip_bound`) is in this module too: it calls the private, infallible DEFLATE core
  directly (see "Checker limits" for why it cannot sit in `flate_gzip` behind `deflate`).
- `flate_inflate`: RFC 1951 decompression of stored, fixed and dynamic blocks after Mark
  Adler's `puff` (canonical decoding, complete code-length code, incomplete literal/length or
  distance code only when it has a single code, no distance before the start of the output).
  Each block starts by decoding bit by bit. A code of at most 9 bits is entered in a table
  once it has been used, and later uses take one lookup. The bit-by-bit decoder alone
  refuses a stream. Nothing is entered ahead of use, because a block can be 10 bits
  long and the sender chooses the block sizes. The fixed codes are built once per stream.
- `flate_gzip`: RFC 1952 decoding (`gunzip`) and `choose_encoding`, the route's
  content-coding decision.

## Byte equality with Rust

Not provided and not needed: Rust `flate2` (miniz_oxide backend) emits dynamic-Huffman blocks
with lazy matching; this encoder emits fixed-Huffman and stored blocks. The outputs differ
byte for byte but decode to the same bytes with any conforming inflater (the reference
decoder here). The 10-byte header is the one Rust writes for `Compression::fast()`:
`1f 8b 08 00 00000000 04 ff` (no flags, mtime 0, XFL 4 "fastest", OS 255 "unknown").
`CHAIN_FAST = 8` plays the role of `Compression::fast()`; `CHAIN_DEFAULT = 128` is a slower,
tighter setting.

## API

    flate_deflate::compress_bound(n) -> usize        // requires n <= MAX_INPUT (1 GiB)
    flate_deflate::deflate(input, out, work, chain) -> Result<usize, i64>
    flate_deflate::gzip_bound(n) -> usize            // requires n <= MAX_INPUT
    flate_deflate::gzip(input, out, work, chain) -> Result<usize, i64>
    flate_inflate::inflate(input, start, out, &mut done) -> Result<usize, i64>
                                                     // done: Inflated { consumed, produced }
    flate_gzip::gunzip(input, out) -> Result<usize, i64>
    flate_gzip::choose_encoding(gzip_q, identity_q, any_q) -> u8
                                                     // 0 identity, 1 gzip, 2 not acceptable

`work` is caller scratch of `WORK_BYTES` (256 KiB), e.g. `&mut scratch_bytes(262144)`; it is
cleared on entry, so output does not depend on its previous contents. For decompression the
output slice is the caller's limit: pass `&mut buf[0..limit]`. Errors: `E_ARGS -6001`,
`E_FORMAT -6002`, `E_LIMIT -6003`, `E_TRUNCATED -6004`, `E_CHECKSUM -6005`, `E_SPACE -6006`,
`E_HEADER -6007`.

`choose_encoding` takes the highest quality, in thousandths (or -1 when absent), that the
request gives `gzip`, `identity` and `*`, and decides exactly as `negotiate`: gzip when
`q(gzip)` (or `q(*)` if gzip is unlisted) is positive and at least an explicit identity
quality; otherwise identity unless `q(identity)` (or `q(*)` if identity is unlisted) is 0;
otherwise 406. Parsing Accept-Encoding (including the parse-failure outcome) belongs to the
HTTP lane. The route's test vectors are a unit test whose assertions follow from the
contract (gzip and 406 are each stated as an "if and only if").

## What is proved

For every function: no access outside a slice, no arithmetic overflow, termination (every
loop has a measure; the decoders' loops are bounded by output growth and by consumed input
bits). In addition:

- `deflate`: `Ok(m)` implies `m <= out.len()` and `65535 * m <= 65542 * n + 524280`, i.e.
  `m <= n + 8 + 7n/65535` (each block costs at most 7 bytes over its input, plus one byte
  for the final partial bit buffer). Conversely, when `n <= MAX_INPUT`, `work.len() >=
  WORK_BYTES` and `65535 * out.len() >= 65542 * n + 524280`, the result is `Ok` (no refusal
  for lack of space). `compress_bound(n) = n + 9 + floor(7n/65535)` meets that condition.
  The fixed-Huffman attempt is bounded by the stored block's end bit before every symbol, so
  falling back never leaves bytes beyond the bound.
- `gzip`: the same with 18 bytes of framing (`65535 * m <= 65542 * n + 1703910`), and the
  same no-refusal condition; `gzip_bound(n) = compress_bound(n) + 18`.
- `inflate`/`gunzip`: the result (bytes produced) is at most `out.len()`, and `inflate`
  reports `start <= done.consumed <= input.len()`; every write is into `out`, so nothing
  beyond the caller's limit is written; a stream that needs more is refused with `E_LIMIT`
  before the write. Every table entry read from the stream's code is index-checked at run
  time. Every failure is in the declared set (`inflate_failure`, `gunzip_failure`).
- Not proved: that `inflate` decodes RFC 1951 correctly or that `inflate(deflate(x)) == x`
  (no functional model of DEFLATE in the contracts); that is what the conformance run
  checks against zlib.
- `choose_encoding`: the result is 0..2; gzip if and only if the condition above holds; 406
  if and only if gzip is not chosen and identity (or `*` for an unlisted identity) has
  quality 0. So the route's decision is fully specified by the contract.

Bounds are stated multiplied out (`65535 * m <= ...`) because the checker reasons over
linear integer constraints without integer rounding; `compress_bound` is the integer form.

## Conformance (`conformance/`)

    sh libraries/flate2/conformance/compare.sh
    SANITIZE=1 sh libraries/flate2/conformance/compare.sh
    sh libraries/flate2/conformance/bench.sh

The [script](conformance/compare.sh) needs the self-hosted tools and a C11 compiler. `BIN`
selects the tools. It builds the [reference](conformance/reference/src/main.mkt) twice, as is
and with contracts checked, and links the library into it, so every case runs in one process.
The reference shares no code with the library:

- [`zlib_model`](conformance/reference/src/zlib_model.mkt) transcribes the deflater of zlib
  1.2.12 (`deflate.c`, `trees.c`), driven with the output buffer sizes of CPython 3.12.
- [`inflate_model`](conformance/reference/src/inflate_model.mkt) decodes DEFLATE from
  RFC 1951 and reads gzip members as CPython's `gzip.decompress` does.
- [`inputs`](conformance/reference/src/inputs.mkt) repeats CPython's generator with seed
  20261218.

The checks:

1. Makoto gzip and raw DEFLATE at chains 0, 8 and 128 of 33 inputs: empty, small,
   block-boundary (32,767..32,769, 65,534..65,537, 131,070/131,071, 196,606), random,
   repetitive, run-length, long-period, text and mixed, up to 8 MiB. The model decodes each
   to the original, and each output is within the proved bound. 99 cases for each of the
   seven checks, and four that a compressible input gets smaller.
2. 2,769 zlib streams, raw and gzip, at levels 0..9, all five strategies, memory levels
   1/8/9, window bits 9/12/15, with sync and full flushes, inflate in Makoto to the original
   and are read to their last byte. So do 60 members with FEXTRA, FNAME, FCOMMENT and FHCRC.
3. Malformed input is refused with the expected code: 30 streams in
   [`malformed.tsv`](conformance/cases/malformed.tsv) with wrong magic, method or reserved
   flags, header CRC, trailer CRC and ISIZE, trailing bytes, a second member, truncated trailer
   and header fields, reserved block type, stored LEN/NLEN mismatch, literal/length symbols
   286 and 287, distance code 30, distance too far back, missing end of block, HLIT > 286,
   HDIST > 30, over-subscribed and incomplete code-length codes, a leading repeat code,
   repeats past the end, no end-of-block code, an empty input; 80 prefixes of a member; every
   single-bit flip of a member. On 701 flips Makoto and Python agree. The others change
   header fields that nothing checks (48), or reserved FLG bits (3), which Makoto refuses as
   RFC 1952 §2.3.1 requires and Python ignores.
4. Outputs one byte over the limit, and a 64 MiB bomb against a 1 MiB limit.
5. Six raw streams of more than 1024 bytes (dynamic, fixed, Huffman-only with codes of up to
   15 bits, RLE) and two of 120 short blocks of every kind, whole, cut short and with one to
   three flipped bits, 1,808 in all, get Python's verdict, bytes and end of stream.
6. A stream of empty fixed blocks takes at most 10 times the processor time of a stream of
   the same size with long blocks, the least of three measurements in the plain build.

Both builds pass all 6,924 checks. [`expected.txt`](conformance/cases/expected.txt) holds
the counts and five digests: of the inputs, of the 152,679,909 bytes of zlib streams, of
Python's readings of the 752 changed members, of the 1,808 copies of long streams and of
Python's readings of them. They equal those of Python 3.12.16 and zlib 1.2.12, computed from
the functions `inputs`, `python_compresses`, `malformed` and `long_streams` of
`conformance/compare.py` at revision `2b547285e`. The same functions made `malformed.tsv`
and, with seed 7, the benchmark's [`fee-status.json`](conformance/cases/fee-status.json).
The text input is the first MiB of `std/*.mkt` at revision `924fb0a69`, in
[`text.gz`](conformance/cases/text.gz). The Python tool read the files of its own standard
library instead. `SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer. The plain
build passed every check with them here. The build with contracts checked has not run with
them.

[`bench.sh`](conformance/bench.sh) prints size and speed next to the installed `gzip`. Ratio
(output/input) and throughput (MB/s of input per second of processor time) on this Mac under a
load average of about 250, so the throughput is indicative only:

| input | Makoto chain 8 | Makoto chain 128 | gzip -1 | gzip -6 |
|---|---|---|---|---|
| fee-status JSON (2,794 B) | 0.437, 6.5 | 0.437, 6.3 | 0.331, 0.6 | 0.310, 0.6 |
| Makoto source text 4 MiB | 0.278, 9.0 | 0.258, 7.2 | 0.275, 112 | 0.217, 38 |
| random 4 MiB | 1.0001, 4.1 | 1.0001, 4.0 | 1.0003, 48 | 1.0003, 42 |
| zeros 4 MiB | 0.0063, 17 | 0.0063, 17 | 0.0044, 419 | 0.0010, 240 |

The time of `gzip` includes starting it, which is most of it for the JSON.

CPU time of `gunzip` or `inflate` against the decoder without a table, median and range of 7
interleaved pairs under a load average of about 130:

| Input | Checked native build | Self-hosted build |
|---|---|---|
| 4 MiB of text, level 6 | 0.64 (0.61 to 0.65) | 0.48 (0.44 to 0.56) |
| 9,698 bytes of JSON in 1,454 | 0.58 (0.52 to 0.62) | 0.61 (0.56 to 0.70) |
| 48,001 empty fixed blocks in 60,002 bytes | 0.05 (0.00 to 0.05) | 0.12 (0.06 to 0.12) |
| 5,163 smallest dynamic blocks in 60,020 bytes | 1.04 (1.00 to 1.04) | 1.00 (0.93 to 1.19) |
| Dynamic blocks of 1,024 symbols of one bit | 1.70 (1.57 to 1.75) | 0.70 (0.58 to 0.71) |

A lookup costs more than reading a single bit, hence the last row. That stream takes 4.5 ms
for 60 KB, where the empty fixed blocks took 63 ms before. A version of the same day filled
whole tables at the start of each block with 1024 bytes or more ahead. On the empty blocks
it took 1.6 times as long as no table, and 3 times in the self-hosted build. The empty-block ratio is 1.1 now (2.7 self-hosted),
was 41 (69) with those tables and 20 (14) before them.

The fixed-Huffman encoder costs 19-41% in size against `gzip -6` on text and JSON
(level 6 uses dynamic Huffman codes and lazy matching); random data stays within 0.01% of
its size (stored blocks); long runs are limited by the fixed code's 258-byte matches. The
fee-status body still shrinks to 44% of the JSON, which is what the route test asserts.
Dynamic-Huffman encoding is the next step if the ratio matters.

`gunzip` is stricter than Python's `gzip.decompress`: it refuses reserved FLG bits (RFC 1952
§2.3.1 says a decoder must), checks FHCRC (Python discards it unchecked), and refuses any
byte after the member, including the zero padding and concatenated members Python accepts,
and refuses an empty input (`E_TRUNCATED`; Python returns `b""` for zero members).
Rust `GzDecoder` also decodes only the first member; it leaves later bytes unread rather
than refusing them. Niue only encodes with flate2, and its test decodes a single member.

## Checker limits met (frozen compiler d5d61bd, `makoto-linear/4`)

- A `forbids` example must be refuted by the contract, not by the body: `crc32(b"123456789")
  forbids 0xcbf43927` cannot be proved because the contract does not pin the CRC. Exact
  values are `admits` examples (evaluated) and tests whose assertions follow from contracts.
- `#[test]` assertions are proof obligations from the callees' contracts, not evaluations;
  `assert compress_bound(0) == 9` was not provable, `>= 9` is.
- A `Result`-returning function whose ensures name `err_spec(result)` several times (a
  five-way disjunction), or which returns after an `if`-chain that joins a mutable variable
  or after matching another call's `Result`, left its postconditions open ("unsupported
  conditional expression", K0207). The working shape: a private helper with a plain integer
  result and integer contracts does the work (`blocks`, `header_end`, `trailer_status`,
  `gzip_into`), and the public wrapper only maps it to `Ok`/`Err` with early returns; error
  sets are named by a spec function (`inflate_failure`, `gunzip_failure`).
- For the same reason `gzip` cannot call `deflate` and match its `Result` without losing
  `gzip`'s bound and no-refusal clauses; it calls the private `deflate_into`, so it lives in
  `flate_deflate`.
- `unwrap_spec` of a `Result` whose `Ok` payload is a struct is "unsupported record or enum
  expression"; `inflate` therefore returns `Result<usize, i64>` and reports the consumed
  count through `done: &mut Inflated`.
- Examples cannot hold arrays longer than 65,535 elements (E0403), so nothing that needs the
  256 KiB workspace can be an example; `deflate`/`gzip` examples take the refusal path.
- A `loop` whose only exits are `return`s produced ill-formed Core (E0890/E0907 "a path
  completes without Return"), while code after it is "unreachable" (E0735); loops are written
  `while <condition that the invariant keeps true>`.
- `*w` on a `&mut` struct parameter is refused (E0505); fields are saved and restored one by
  one.
