# flate2: gzip and DEFLATE for Makoto 0.2

Status (2026-12-31): `check` passes with nothing open (45 functions, 1145 obligations,
31 examples); `test --native` passes (34 tests and examples, all agree natively); the
conformance run against Python 3.12 zlib/gzip passes (counts below). Plain directory,
untracked.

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
byte for byte but decode to the same bytes with any conforming inflater (Python zlib/gzip
here). The 10-byte header is the one Rust writes for `Compression::fast()`:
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

## Conformance (`conformance/compare.py`, Python 3.12 `zlib` and `gzip`)

    /opt/homebrew/bin/python3.12 -B libraries/flate2/conformance/compare.py --kamotsu $K

1. Makoto gzip and raw DEFLATE at chains 0, 8 and 128 of empty, small, block-boundary
   (32,767..32,769, 65,534..65,537, 131,070/131,071, 196,606), random, repetitive, run-length,
   long-period, text and mixed inputs up to 8 MiB decompress in Python to the original, and
   each output is within the proved bound.
2. Python raw and gzip output at levels 0..9, all five strategies, memory levels 1/8/9,
   window bits 9/12/15, with sync and full flushes, and gzip headers with FEXTRA, FNAME,
   FCOMMENT and FHCRC, inflates in Makoto to the original.
3. Malformed input is refused with the expected code: wrong magic, method or reserved flags,
   header CRC, trailer CRC and ISIZE, trailing bytes, a second member, truncated trailer and
   header fields, reserved block type, stored LEN/NLEN mismatch, literal/length symbols 286
   and 287, distance code 30, distance too far back, missing end of block, HLIT > 286,
   HDIST > 30, over-subscribed and incomplete code-length codes, a leading repeat code,
   repeats past the end, no end-of-block code, an empty input; every prefix of a member; every single-bit
   flip of a member (Makoto and Python agree, except that Makoto refuses reserved FLG bits as
   RFC 1952 §2.3.1 requires and Python ignores them); outputs one byte over the limit, and a
   64 MiB bomb against a 1 MiB limit.
   Six raw streams of more than 1024 bytes (dynamic, fixed, Huffman-only with codes of up to
   15 bits, RLE) and two of 120 short blocks of every kind, whole, cut short and with one to
   three flipped bits, get Python's verdict, bytes and end of stream.
4. A stream of empty fixed blocks takes at most 10 times the CPU time of a stream of the
   same size with long blocks.
5. Ratio and throughput next to zlib.

Last run (2026-12-18, seed 20261218, `--no-build` after `kamotsu build` of the driver):
`all 5094 checks passed` in 3 min 29 s: 99 inputs x chains for each Makoto -> Python check
(gzip and raw DEFLATE decompress to the original, within the proved bound, Rust header,
Makoto round trip), 2,769 Python streams inflated in Makoto, 60 optional-header members,
30 hand-made defects refused with the expected code (7 of them accepted by Python and
refused here on purpose, listed above), 80 truncations, 701 single-bit flips where Makoto
and Python agree and none where they disagree, the limit tests, and a 64 MiB bomb refused at
a 1 MiB limit in about 50 ms.

Run of 2026-12-31 with the decoding table: `all 6918 checks passed`. It adds the long
streams, 1,332 accepted and 476 refused exactly as Python does, and the empty blocks. Every
other count is unchanged.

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

Ratio (output/input) and throughput (MB/s of input) on this Mac under a load average of
about 300, so throughput is indicative only. Makoto is the checked native build (runtime
safety checks kept) running in the driver process; zlib is CPython's `gzip.compress`.

| input | Makoto chain 8 | Makoto chain 128 | zlib level 1 | zlib level 6 |
|---|---|---|---|---|
| fee-status JSON (2,794 B) | 0.437, 46.6 | 0.437, 37.3 | 0.331, 84.4 | 0.310, 109.3 |
| Python stdlib text 4 MiB | 0.315, 42.8 | 0.295, 21.6 | 0.303, 101.3 | 0.248, 30.9 |
| random 4 MiB | 1.0001, 33.2 | 1.0001, 31.9 | 1.0003, 38.8 | 1.0003, 55.2 |
| zeros 4 MiB | 0.0063, 91.2 | 0.0063, 82.2 | 0.0044, 417.4 | 0.0010, 422.7 |

The fixed-Huffman encoder costs 25-40% in size against zlib level 6 on text and JSON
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
