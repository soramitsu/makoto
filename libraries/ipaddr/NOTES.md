# ipaddr

IP address text for the Niue Pay middleware port: Rust `core::net` parsing and
`Display` (Rust 1.99.1, `library/core/src/net/parser.rs`, `ip_addr.rs`), the
canonical-address rule of the KYC vault and FI backend, socket addresses and
address classes. Makoto 0.2, `makoto-linear/4`, no dependencies, no
capabilities, allocation-free.

## Status

| Check | Result (2026-12-18, frozen `head-d5d61bd` kamotsu) |
| --- | --- |
| `$K --package libraries/ipaddr check` | passed: 673 obligations proved, 0 open; 35 functions, 9 spec functions, 3 lemmas, 28 examples |
| `$K --package libraries/ipaddr test --native` | 28 of 28 examples pass in the interpreter; 28 agree natively, 0 disagree |
| `sh libraries/ipaddr/conformance/compare.sh` | plain build and build with contracts checked: 3,920,706 texts, 1,269,897 read as an address, 0 different from the address rules of Python 3.12 `ipaddress` |

`$K = /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`.

## Used surface in niue-payments

`rg -n 'IpAddr|Ipv4Addr|Ipv6Addr|is_loopback|is_private|is_link_local|SocketAddr|peer_addr'`
over `niue-core`, `niue-core/operator-gateway`, `niue-fi-core/backend`,
`niue-fi-core/kyc-vault` (tests excluded):

| Rust | Where | Ported as |
| --- | --- | --- |
| `IpAddr::from_str` + `to_string() == value` | `kyc-vault/src/audit/client_ip.rs` (already a Makoto kernel, `niue-makoto/client_ip`), `backend/src/auth_source.rs` `canonical_ip` | `canonical` |
| `IpAddr::from_str` | same | `parse`, `parse_v4`, `parse_v6` |
| `addr.ip().to_string()` (`peer_addr`, audit `client_ip` fields) | `core/src/main.rs`, `backend/src/main.rs` | `format` |
| `SocketAddr::from_str` | `operator-gateway/src/config.rs` (`GATEWAY_BIND_ADDR`) | `parse_socket` |
| `Ipv4Addr::is_loopback`, `Ipv6Addr::is_loopback` (via `url::Host`) | `core/src/bin/kotodama_deploy.rs` `transport_allowed` | `is_loopback` |
| `HashSet<IpAddr>` membership, equality | `auth_source.rs`, `client_ip.rs` | compare `Ip` fields |

Added because the assignment asks for them, with no service caller today:
`is_unspecified`, `is_private`, `is_link_local`, `is_unique_local`,
`to_ipv4_mapped`, `to_canonical` (each exactly the Rust std method).

Left out: `SocketAddr` formatting, the IPv6 flow label (always 0 in parsed
text), `Ipv6Addr::is_global`/`is_documentation`/multicast classes (unstable or
unused), CIDR networks (the services refuse CIDRs).

## Public API (`src/ipaddr.spec.mkt`)

`Ip { family: 0|4|6, hi, lo }` is `Option<IpAddr>` with the layout of
`niue-makoto/client_ip`'s `Addr` and `failure_limit`'s peer key (IPv4 in the low
32 bits of `lo`). `Socket { family, hi, lo, port, scope }`.

| Function | Contract (proved) |
| --- | --- |
| `parse_v4(&[u8]) -> Ip` | family 0 or 4; consistent fields; an accepted text is exactly the dotted decimal of the address (`v4_spelled_at`) |
| `parse_v6(&[u8]) -> Ip` | family 0 or 6; an accepted text is 2..45 bytes of hex digits (either case), `:`, `.` |
| `parse(&[u8]) -> Ip` | both of the above (`read_as`) |
| `canonical(&[u8]) -> Ip` | as `parse`; an accepted IPv6 text is at most 39 bytes, lowercase only |
| `format(Ip, &mut [u8]) -> usize` | length at most `out.len()` and 39; bytes past it unchanged; 0 for no address; 7..15 for IPv4 and at least 2 for IPv6 when `out` has room |
| `to_ipv4_mapped`, `to_canonical` | exact characterisation |
| `is_loopback`, `is_unspecified`, `is_private`, `is_link_local`, `is_unique_local` | `result ==` the Rust definition |
| `parse_socket(&[u8]) -> Socket` | family 0, 4 or 6; failure is `NO_SOCKET`; IPv4 has scope 0 and a 32-bit address |

### What is proved, and what is only tested

Proved: memory and arithmetic safety, termination, the IPv4 spelling in both
directions of `parse_v4` acceptance (soundness: an accepted text spells the
address; the address is the only one that text can mean), the character and
length screen of IPv6 texts, the `format` frame (nothing past the returned
length is touched, nothing at all on refusal), the classification formulas.

Tested only (differential harness): completeness (every Rust-accepted text is
accepted), the IPv6 group values, that `format` writes exactly Rust's `Display`
text, `canonical` agreeing with `to_string() == value`, socket parsing. As in
`client_ip`, examples are checked against the contract and executed, so they
do not establish completeness either.

## Rust parser details reproduced

* `read_radix_max_digits`: a fourth decimal digit (or fifth hex digit) fails
  the whole number rather than ending it; a leading `0` must stand alone in an
  IPv4 octet.
* IPv6 `read_groups` tries an embedded IPv4 address before each group when two
  slots remain; an embedded IPv4 before `::` refuses the address; `::` stands
  for at least one group (`1:2:3:4:5:6:7::` is valid, `1::2:3:4:5:6:7:8` is not).
* `IpAddr::from_str` reads IPv4 first and never falls back once IPv4 succeeds.
* Ports and scope ids use `read_decimal`: unlimited leading zeros, refusal on
  overflow (`1.2.3.4:000000000000000000080` is port 80, `:65536` fails).
* `Display` for IPv6 writes `::ffff:a.b.c.d` for IPv4-mapped addresses only (not
  for the deprecated IPv4-compatible `::a.b.c.d`), and compresses the first
  longest run of two or more zero groups.
* `Ipv6Addr::is_loopback` is `::1` only: `::ffff:127.0.0.1` is not loopback.

## Conformance (`conformance/`)

`conformance/` is a binary package (`ipaddr_vectors`) reading records
`[len: u8][text]` on stdin and printing, per record: `parse`, `parse_v4` and
`parse_v6` families, `canonical`, the `format` bytes, the five class flags,
`to_ipv4_mapped`, `to_canonical`, `parse_socket`.

```sh
sh libraries/ipaddr/conformance/compare.sh
```

The [script](conformance/compare.sh) needs the [self-hosted
tools](../../toolchain/README.md), a C11 compiler and about 575 MB of
temporary space. `BIN` selects the tools, by default `target/toolchain`. The
[reference](conformance/reference/src/main.mkt) transcribes Python 3.12.16's
`ipaddress` module. It generates the 3,920,706 texts (seed 20261218, 1,269,897
of them addresses) and compares every line, for the plain build and for the
build with contracts checked. The script pins the SHA-256 of the records and
of the expected lines. Both digests were computed with Python from `corpus`
and `reference` of `conformance/compare.py` at revision `924fb0a69`.

`SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer to every
build. With `SAMPLE=N` as well, only one more build has them. It reads every
Nth text, the last and the longest ones, which the shared
[sampler](../conformance/sample/src/main.mkt) chooses. `SAMPLE=20` ran here:
196,081 texts.

Corpus: the Rust std parser test vectors and the `client_ip` cases; every
dotted text of three and four parts over 28 octet spellings (leading zeros,
256..1000, empty, signs, letters, spaces, a non-ASCII digit) and 20,000 of five
parts; 60,000 IPv6 addresses over 8 group values in canonical, exploded,
unpadded and uppercase spellings, and for 30% also zero-padded uppercase, every
alternative `::` placement, the embedded-IPv4 form, bracketed and zoned texts;
mapped and compatible IPv4 forms; socket texts over 13 hosts and 12 ports;
every one-byte insert, replace and delete (32-symbol alphabet) of 1,503 valid
texts; 100,000 random texts over that alphabet; 2,000 random byte strings.

Deliberate differences from Python's module:

* Python 3.12 accepts IPv6 zone ids (`fe80::1%eth0`); Rust refuses them, and so
  does `ipaddr` (the reference refuses any `%`).
* Rust's `is_private`, `is_link_local`, `is_unique_local`, `is_loopback`,
  `is_unspecified` are computed from explicit networks; Python's `is_private`
  is a wider IANA set.
* Python has no `SocketAddr` parser: the reference composes `ipaddress` with
  the Rust grammar for `:port` and `%scope`.

Python 3.12.16 prints IPv4-mapped addresses as `::ffff:a.b.c.d`, as Rust does,
so `format` and `canonical` are compared with `str()` unchanged.

## Checker notes (frozen compiler)

* `ensures forall |k in 0..8| g[k] <= 65535` after eight straight-line stores
  stayed open with `native proof limit: inequalities per branch [K0207]`; a loop
  with `invariant forall |j in 0..k| g[j] <= 65535` proves it (`groups_of`).
* Two overflow obligations (`e + 1`, `h.end + 2`) proved in the library's own
  `check` but stayed open when the same library was checked as a dependency of
  the conformance package ("no bounded linear refutation"). Rewritten to
  `usize::MAX` as the failure sentinel and `e - h.end < 2`. Owner: dependency
  re-verification is not stable for borderline linear facts.

## Decisions for the owner

* `ipaddr` duplicates the IPv4 lemmas of `niue-makoto/client_ip` (same models,
  same names) rather than depending on it; `client_ip` remains the vault's
  kernel. A later merge can make `client_ip` call `canonical`.
