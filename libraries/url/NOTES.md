# url

Absolute `http`/`https` URLs as the Niue services use them (url 2.5.9, the
WHATWG URL Standard) and `application/x-www-form-urlencoded`
(form_urlencoded 1.2.3), for the Niue Pay middleware port. Makoto 0.2,
`makoto-linear/4`, no dependencies, no capabilities, allocation-free: the
serialization lives in a caller buffer and `Url` holds the spans of its parts.

## Status

| Check | Result (2026-12-18, frozen `head-d5d61bd` kamotsu) |
| --- | --- |
| `$K --package libraries/url check` | passed: 1,212 obligations proved, 0 open; 74 functions, 3 spec functions, 0 lemmas, 26 examples |
| `$K --package libraries/url test --native` | 26 of 26 examples pass in the interpreter; 26 agree natively, 0 disagree |
| `$K --package libraries/url/conformance build` | passed: 1,376 obligations (library and harness) |
| Conformance (below) | 966,318 records (571,571 parses, 266,547 accepted; 94,298 mutator chains; 50,169 origin pairs; 50,256 form serializations; 200,024 form bodies), 0 mismatches |

`$K = /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`.

## Used surface in niue-payments

`rg -n 'Url::parse|path_segments_mut|query_pairs_mut|set_query|set_path|byte_serialize|ascii_serialization|port_or_known_default|\.domain\(\)|host_str|web::Query'`
over `niue-core`, `niue-core/operator-gateway`, `niue-fi-core/backend`,
`niue-fi-core/kyc-vault` (tests excluded):

| Rust | Where (examples) | Ported as |
| --- | --- | --- |
| `Url::parse` of configured origins and endpoints, then `scheme()`, `host_str()`, `username()`, `password()`, `path()`, `query()`, `fragment()` checks | `backend/src/config.rs:734`, `backend/src/main.rs:949`, `core/src/main.rs:781`, `kyc-vault/src/config.rs:94`, `operator-gateway/src/config.rs:276-297`, `backend/src/auth.rs:223-313` | `parse` (spans give every part; credentials are refused outright) |
| `url.origin().ascii_serialization()` and origin equality | `operator-gateway/src/config.rs:150`, `backend/src/config.rs:736`, `native_browser_http.rs:186`, `routes_kagemusha_issuer.rs:282`, `niue_requests.rs:334`, `validation_fee_submission.rs:110`, `online_device_recovery_protocol.rs:210`, `core/src/kagemusha_issuer.rs:627` | `s[0..u.path_start]`, `same_origin` |
| `url.host()` is an IPv4 or IPv6 loopback | `core/src/bin/kotodama_deploy.rs` `transport_allowed` | `is_loopback`, `host_kind`, `v4`, `v6_hi`/`v6_lo` |
| `url.domain()` | `operator-gateway` `relying_party_id` | `host_kind == DOMAIN`, `s[host_start..host_end]` |
| `port()`, `port_or_known_default()` | Torii endpoint canonicalization (`core/src/main.rs`, `backend/src/main.rs`) | `has_port`/`port`, `port_or_default` |
| `path_segments_mut().pop_if_empty().push(..)` / `.extend(..)` | `backend/src/main.rs:4137`, `backend/src/iroha_client.rs:1229` | `pop_if_empty`, `push_segment` |
| `query_pairs_mut().append_pair(..)` | `backend/src/iroha_client.rs:1233`, `backend/src/auth.rs:5021` | `append_pair` |
| `set_query(Some(..))` | `backend/src/main.rs` `torii_get_bytes`, `operator-gateway/src/main.rs:583` (proxy) | `set_query` |
| `set_path(..)` | `operator-gateway/src/main.rs:581` (allow-listed proxy paths) | `set_path` (strict) |
| `form_urlencoded::byte_serialize` | `backend/src/auth.rs:2408` (otpauth label) | `form_serialize` |
| `web::Query<T>` (serde_urlencoded over `form_urlencoded::parse`) | several handlers | `form_next` + `form_decode` |

Left out: other schemes (`ws`, `file`, `data`, opaque paths), relative
references and `Url::join`, IDNA (`xn--` and non-ASCII hosts), user names and
passwords, `set_host`/`set_port`/`set_scheme`/`set_fragment`, `query_pairs()`
on a `Url` (use `form_next` on `s[path_end + 1..query_end]`), the serde
mapping of `web::Query` onto structs (callers match names themselves).

## Public API (`src/url.spec.mkt`)

`Url { ok, error, scheme, host_kind, host_start, host_end, port, has_port,
path_start, path_end, has_query, query_end, has_fragment, len, v4, v6_hi,
v6_lo }` describes `s[0..len]`; `s[0..path_start]` is the origin
serialization. `shape(u)` (spans ordered, scheme and host kind known) and
`flags(u)` (`has_query`, `has_fragment`, `has_port` agree with the spans) are
the public models.

| Function | Contract (proved) |
| --- | --- |
| `parse(input, out) -> Url` | accepted: `shape`, `flags`, `len <= out.len()`, bytes of `out` after `len` unchanged; refused: `out` unchanged, `len == 0`; inputs under 8 bytes refused |
| `valid(u, capacity) -> bool` | `== (u.ok && shape(u) && u.len <= capacity)`, what the mutators require |
| `port_or_default(u) -> u16` | the port, else 80 / 443 by scheme |
| `same_origin(a, sa, b, sb) -> bool` | true only for equal `path_start` and equal origin bytes |
| `is_loopback(u) -> bool` | `== (IPv4 in 127.0.0.0/8 or IPv6 ::1)` |
| `pop_if_empty(u, s) -> Url` | always ok, `shape` kept, origin and path start kept, `len` not larger, bytes before `path_end - 1` and after the old `len` unchanged |
| `push_segment(u, s, segment) -> Url` | ok: `shape`, origin and path start kept, bytes before the old `path_end` unchanged, bytes after the new `len` unchanged; refused: `s` unchanged |
| `append_pair(u, s, name, value) -> Url` | ok: `shape`, path unchanged, `has_query`, prefix and tail unchanged; refused: `s` unchanged |
| `set_query(u, s, query, present) -> Url` | ok: `shape`, path unchanged, `has_query == present`, prefix unchanged; refused: `s` unchanged |
| `set_path(u, s, path) -> Url` | ok: `shape`, `path_end == path_start + path.len()`, origin unchanged; refused: `s` unchanged; empty path refused |
| `form_serialize(input, out) -> Written` | ok: `input.len() <= n <= 3 * input.len()`, `n <= out.len()`, tail unchanged; always ok when `out` has `3 * input.len()` bytes (and the input is at most `MAX_PART`); refused: `out` unchanged |
| `form_next(input, at) -> Pair` | spans ordered within `at..next <= input.len()`, the sequence is non-empty; none found is `NO_PAIR`, always so at the end |
| `form_decode(input, start, end, out) -> Written` | ok: in range, `n <= out.len()`, `n <= 3 * (end - start)`, tail unchanged; refused: `out` unchanged |

### What is proved, and what is only tested

Proved: memory and arithmetic safety, the contracts above (spans, frames and
refusals), the examples. Only tested (differential run): that the accepted set
and the serialization are exactly the strict profile below, that the IPv6
parser and serializer are url's, that the mutators write what url writes, that
the form encoder equals `quote_plus` and the decoder equals `parse_qsl` and
`String::from_utf8_lossy`. The contracts do not describe the bytes written
(only which bytes stay unchanged).

## The strict profile (deliberate differences from url 2.5.9)

`parse` accepts exactly the inputs that WHATWG parsing leaves unchanged except
for these normalizations, which it performs the same way: scheme and domain
lowercased, IPv6 written in WHATWG canonical form, the scheme's default port
removed, an empty path written `/`, and `'` in the query written `%27`. It
refuses, where url would repair or accept:

| Input | url 2.5.9 | here |
| --- | --- | --- |
| user name or password (`a@b`, `:@`) | accepted | `Credentials` (every service refuses them anyway) |
| scheme other than `http`/`https` | accepted | `Scheme` |
| `http:a`, `http:/a`, `http:///a`, backslashes | repaired | `Scheme` / `Host` / `Character` |
| bytes outside `!`..`~`: space, tab, LF, CR, controls, non-ASCII | stripped or percent-encoded | `Character` |
| empty host | refused | `Host` |
| `xn--` labels, labels over 63 bytes, hosts over 253 bytes, trailing dot, `%` in the host | IDNA / accepted | `Host` |
| IPv4 not in four canonical decimal octets (`127.1`, `0x7f.0.0.1`, `010.0.0.1`, `2130706433`) | normalized | `Ipv4` |
| empty port (`a:`), leading zeros (`a:080`) | accepted | `Port` |
| `.`/`..` segments (also `%2e` spellings) | resolved | `Path` |
| characters outside the URL code points in path, query or fragment (`"`, `<`, `>`, `` ` ``, `{`, `}`, `|`, `^`, `[`, `]`, `\`, a second `#`), invalid `%` escapes | percent-encoded or kept | `Path` / `Query` / `Fragment` |
| input over 4,096 bytes | accepted | `TooLong` |

Mutators: `push_segment` refuses a segment with tab, CR or LF (url drops those
bytes silently); `set_path` accepts only a path `parse` would accept as it is
(url percent-encodes `?`, `#` and other characters and resolves dot
segments). Every operation refuses with `Buffer`, leaving `s` unchanged, when
the result does not fit the caller's buffer. Encoders refuse inputs over
`MAX_PART` (16 MiB).

## Conformance

```sh
sh libraries/url/conformance/compare.sh    # from the repository root
```

`BIN` names the directory of the [self-hosted tools](../../toolchain/README.md) and
`SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer to every build. The
driver then takes about 50 times as long, because the self-hosted C checks loop invariants
when it runs and the sanitizers keep the C compiler from simplifying those checks. With
`SAMPLE=N` as well, only one more build has them. It reads every Nth record of each kind,
the last and longest ones, and all refused URLs, which the shared
[sampler](../conformance/sample/src/main.mkt) chooses.

Last run, 2027-01-01, macOS arm64: both builds matched all 966,318 records (571,571
parses with 266,547 accepted, 94,298 mutator chains, 50,169 origin pairs, 50,256 form
serializations and 200,024 form bodies). With `SAMPLE=47` the sanitized build matched
335,711 of them, among them all 320,672 with a refused URL. The full set has not run with
the sanitizers.

[compare.sh](conformance/compare.sh) builds the [driver](conformance/src/main.mkt) with
and without the companion contracts and compares every line with a
[reference](conformance/reference/src/main.mkt) that shares nothing with the library:
the strict profile, the WHATWG IPv6 parser and serializer after url 2.5.9 `host.rs`,
and url's encode sets, mutators and forms. A line holds the error codes and whether
untouched bytes stayed untouched.

The digests in the script are those of the Python reference that this one replaced
(`compare.py` in this directory at revision `924fb0a69`, seed 20261218). Python 3.12's
own parsers agreed with it on the same records: `urllib.parse.urlsplit` and `ipaddress`
on every accepted URL (scheme, host or address value, port, path, query, fragment),
`urllib.parse.quote_plus(safe="*")` with `~` encoded for the form serializer, and
`parse_qsl(keep_blank_values=True, errors="replace")` on ASCII bodies.

Corpus: service URLs, every byte value in host, port, path, query, fragment and
IPv6 positions, every port 0..69,999, random URLs (half from a generator that
mostly produces accepted URLs), byte mutations, the 4,096-byte limit, random
mutator chains at exact, short and roomy buffer sizes, origin pairs, every byte
and random strings through the form serializer at several capacities, form
bodies with invalid escapes and invalid UTF-8.

## Findings in the services

- `backend/src/auth.rs:240` `is_loopback_webauthn_origin` compares
  `url.host_str()` with `"::1"`, but url returns `"[::1]"` for an IPv6 host, so
  `http://[::1]:port` is never treated as a loopback WebAuthn origin.
  `routes_kagemusha_issuer.rs:285` uses `"[::1]"` correctly. With this library
  the test is `is_loopback(u)` (or `host_kind == IPV6 && v6_hi == 0 && v6_lo == 1`).

## Checker and compiler limits met (with minimal reproductions)

1. Functional struct update `Url { len: n, ..u }` is documented but refused by
   the 0.2 front end (E0100 "not yet supported"): write the whole literal.
2. A `&mut` call inside an arithmetic expression (`put_v6(&mut tmp, ..) + 2`)
   is E0655: bind it with `let` first.
3. `let a: &[u8] = &d[x..y];` is E0212 (local reference bindings): pass the
   slice expression as the argument.
4. A well-formedness predicate with disjunctions (`(scheme == 1 && host_start
   == 7) || (scheme == 2 && host_start == 8)`, `has_query || query_end ==
   path_end`, ...) checked by `ensures result == shape(u)` exceeds the 128
   surviving branches (K0207 "number of branches"). Linear forms
   (`host_start == scheme + 6`, ranges) and moving the boolean flags to a
   separate predicate (`flags`) prove.
5. A function that chains about thirty buffer writes after a long validation
   (`parse_into` writing as it went) leaves `s[ps]`, preconditions of later
   writes and frame postconditions open (K0207 "one-layer recursive
   equations"). Computing the layout arithmetically first and writing in a
   separate `render` helper with no postcondition proves; likewise each
   mutator calls one `insert_*`/`replace_*` helper whose frames are stated
   against `old(s)`. Five chained writes with frames (`open_gap`, an optional
   separator, name, `=`, value) still exceed the branch limit for the tail
   frame; three chained writes per helper (`insert_pair` over `write_kv`) prove.
6. Private helpers are seen only through their contracts (`is_digit` needs
   `ensures result == (b >= 48 && b <= 57)` for `t[i] - 48` to be proved in a
   caller); a nested digit loop needs the start index (`j0`) to prove the outer
   loop's measure decreases.
7. Loop counters adding up to three per byte need a length bound
   (`requires t.len() <= MAX_PART`) to rule out overflow.

## Decisions for the owner

- The profile refuses credentials, IDNA, non-canonical IPv4, empty or
  zero-padded ports and anything WHATWG would repair. Configuration values
  that relied on repairs (e.g. a trailing dot or `HTTP://Host:080`) would now
  be refused at start-up; the services' own validation already refuses most of
  them.
- Fix `is_loopback_webauthn_origin` (above) when that code is ported.
