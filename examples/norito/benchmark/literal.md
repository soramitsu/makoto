# Norito text literal formatting and parsing

On an Apple M4 Max, Makoto formatted and parsed checksummed Norito text literals **7.39–16.03× faster** than Rust when Rust received prevalidated `&str` inputs, measured by median thread CPU time. The bodies contained 64 or 4,096 bytes of ASCII or mixed UTF-8. Makoto automatically recognized the CRC-16/IBM-3740 loop in the ordinary Norito source. The operations and byte representation came from each library's public `literal::format` and `literal::parse`. [Makoto calls](literal.mkt) · [Rust calls and parity checks](literal.rs)

Each row gives median thread CPU nanoseconds per complete operation on December 3, 2026. The Rust column uses prevalidated `&str`. The source-loop column uses a second build of the same generated C with `MK_CCITT_TEST_SOURCE`, which executes the checked Makoto CRC loop and keeps UTF-8 acceleration enabled.

| Body bytes | Text | Operation | Makoto | Rust | Rust / Makoto | Makoto source loop |
| ---: | --- | --- | ---: | ---: | ---: | ---: |
| 64 | ASCII | Format | 43.20 | 420.53 | 9.73× | 775.05 |
| 64 | ASCII | Parse | 24.07 | 190.82 | 7.93× | 776.55 |
| 64 | Mixed UTF-8 | Format | 35.45 | 432.98 | 12.21× | 786.14 |
| 64 | Mixed UTF-8 | Parse | 23.19 | 171.39 | 7.39× | 780.97 |
| 4,096 | ASCII | Format | 1,098.79 | 15,635.42 | 14.23× | 47,911.05 |
| 4,096 | ASCII | Parse | 949.06 | 15,210.86 | 16.03× | 47,654.70 |
| 4,096 | Mixed UTF-8 | Format | 1,551.92 | 15,343.83 | 9.89× | 49,941.65 |
| 4,096 | Mixed UTF-8 | Parse | 1,379.88 | 14,740.80 | 10.68× | 48,740.40 |

The public Makoto formatter validates UTF-8 and writes into a reusable caller-owned buffer. Rust formats a new owned string and drops it during timing. Both parsers borrow the body. Across the Rust `&str` cases Makoto used less thread CPU time in 120 of 120 paired samples and less elapsed time in 115. With a raw body or candidate on both sides, Rust called `std::str::from_utf8` inside the timed operation. Rust then used 8.48–15.68× as much median thread CPU time. Makoto won 120 of 120 raw-input CPU pairs and 115 elapsed pairs. Over the 16 cases from both input modes the Makoto source-loop build used 17.94–50.21× as much median thread CPU time as the automatic build.

## Reproduce

Run from the Makoto checkout with the local libraries populated and the Iroha checkout beside it.

```sh
python3 examples/norito/benchmark/literal.py --iroha ../iroha --target-slot norito-conformance --source-crc --samples 15 --mib 2
```

Each case rotates 16 prepared bodies or candidates. Before timing, the driver compares every formatted byte with Rust, decodes in both directions, checks the exact borrowed address, and exercises insufficient space, malformed checksums and invalid input. After a warm-up, each of 15 alternating pairs processes 2 MiB of body data per implementation on the same user-initiated thread. The driver consumes output bytes on every iteration and checks both sample totals. Corpus construction happens before timing. The elapsed measurements include other work scheduled on this host. [Runner](literal.py) · [Timing code](timing.rs)

Apple Clang 21.0.0 compiled the checked Makoto C at `-O3`. Rust 1.99.1 linked the optimized Iroha Norito library with its default SIMD support. The runner used the same private copy of the Rust library for both C builds.

| Measured identity | Value |
| --- | --- |
| Makoto compiler executable SHA-256 | `5f08b73d674c3aae882003f06eb3b6ebac3f5074675e68ba5809ee9ac144bb47` |
| Checked benchmark Core | `sha256:7031c2832165d825c8bb1495885adfafa7ba1093b4d426074c003783faa0ca6c` |
| Iroha checkout HEAD | `de9ae2fce1a75f4b8c59f15b752c1afa5eb6b80e` |
| Linked Rust Norito rlib SHA-256 | `4e39cd7fe387e35c92282d5793e1f6ec6e7e51e8f2d37c3ea7be5c51093d5ca8` |

The Iroha working tree also contained changes to the Norito package manifest, literal parser and core encoder. The runner records the modified Norito paths with the linked artifact identity.
