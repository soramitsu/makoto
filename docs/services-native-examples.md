# Native observations for the framework libraries

This check compares the checked native programs against the interpreter on the
same exported sources. It covers the library cases, including linked cases.
The separate [applications](../scripts/check-services-frameworks.py) exercise
larger inputs such as a full HTTP exchange.

Run from a frozen checkout with the native recipe, TLS provider and Python
3.11 or newer available. The driver copies the executable into a private
directory and uses that copy for the whole sequence.

```sh
export RUSTUP_TOOLCHAIN=1.94.1
cargo build --release --locked --offline -p kamotsu
python3 -B scripts/check-services-frameworks.py --native-examples
```

Append `--package tokio` or `--package actix_web` for one linked inventory.
The [driver](../scripts/check-services-frameworks.py) supplies the recorded
world and the same capability budget as the ordinary library release.
Every distinct test and example name must pass once in interpreter mode
and once in native mode. A skipped case fails the comparison, even when
`kamotsu test --native` itself exits successfully. Coverage, the source tree
and ordered obligation inventory must still match the release. The driver
verifies both builds with the evidence cache disabled and compares the
lock, library Core, Ofuda and evidence files byte for byte.

## The earlier skips

On Apple ARM64 the original harness ran 82 of 196 Tokio cases and 322 of
499 Actix Web cases. All skipped cases were examples. The Actix Web counts
include Tokio as a dependency.

| First reason for `K0506` | Tokio | Actix Web |
| --- | ---: | ---: |
| Input contains a linear constructor | 82 | 124 |
| Linear result type needs a consumer | 20 | 30 |
| Result type can contain `Shared` | 12 | 23 |

The earlier executable had SHA-256
`52e12da5b3071b00a5d9052841edaba2b41f322442ed6540b8a51c16efa41e94`.
Running the new `--native-examples --package tokio` check against that
executable stopped at `tokio native incomplete`.

A static result type such as `Result<TcpListener, NetError>` used to prevent
comparison even when the call returned the error variant. A detached
receiver with `cell: None` also failed at argument construction.

## What the harness accepts

The [fixture builder](../crates/kamotsu/src/native/harness/detached.rs)
handles an explicit one-field linear constructor at the outermost argument
of an example declared in the defining module. It accepts an absent option,
a zero byte, the invalid POSIX handle sentinels `0` and `1`, or a non-linear
record of ordinary data with no live shared owner, cell or task. The
[POSIX handle table](../crates/makoto-cgen/src/host_io.c) uses generation
numbers starting at one in the high 39 bits. Neither sentinel can name an
open resource. Integer fields in a fixture record must be between −1 and
2²⁴ − 1. Arguments use the same evaluated values as the interpreter.

By-value calls take ownership of their arguments. For example, the
ordinary value builder can pass `Some(None)` to a function taking
`Option<Option<Tag>>` even when `Tag` is linear. The callee consumes the
outer option. The builder still refuses a nested linear constructor such
as `Some(Some(Tag { mode: 0 }))`.

The harness observes results and each final mutable referent before
consuming its remaining owners. It uses Core `Unpack` for the wrapper and
moves a linear sum into an exhaustive `Switch`. A normal branch can
discard only non-linear payloads. If a native execution unexpectedly
produces a linear payload, the branch binds it and faults. For enums
with payloads, the observer tests every declared tag and faults on any
other tag, even when the last variant has no fields. An unexpected shared
value prints a marker outside the canonical rendering. The harness never
guesses a live handle, dereferences a missing payload or drops a linear
owner.

Each case runs in its own checked process. An unexpected linear branch
ends that process with a fault. This is a failed comparison, with no
claim of orderly cleanup on that path. A live channel, task or socket
would require its own constructor and consumer. These examples exercise
detached values and error paths. The application drivers exercise actual
resource acquisition and shutdown separately.

Run the construction, observation, refusal and mismatch controls with

```sh
cargo test --release --locked --offline -p kamotsu --lib native::harness
cargo test --release --locked --offline -p kamotsu --test host \
  sanitizers_run_every_harnessed_case_before_refusing_a_skipped_one -- --ignored
```

The unit controls validate the generated Core, emit the checked C suite
and run the Core in the interpreter. One control substitutes tag 2 for the
observed tag of a two-variant enum. Another uses a function returning
`Option<Shared<u8>>` to check both refusal of a live shared value and
the `<unexpected-shared>` marker when an expected `None` changes to
`Some`. The second command needs the Apple ARM64 sanitizer recipe. An
unsupported linear token still causes `K0506` and fails sanitizer
qualification.

## Instrumented execution

The following additional check retains all machine-readable records,
including one per case for the interpreter, checked native, AddressSanitizer
and ThreadSanitizer modes. Use the same immutable executable as above.

```sh
set -eu
work=$(mktemp -d)
tool="$PWD/target/release/kamotsu"
export KAMOTSU_EVIDENCE_CACHE=off
for lib in serde_json tokio http1 actix_web; do
    mkdir "$work/$lib"
    cp -R "libraries/$lib/src" "libraries/$lib/Kamotsu.toml" "$work/$lib/"
done
"$tool" --package "$work/serde_json" --message-format json test --native --sanitize \
    > "$work/serde_json.jsonl"
for lib in tokio actix_web; do
    "$tool" --package "$work/$lib" --message-format json test --native --sanitize \
        --world "$PWD/libraries/$lib/conformance/world.json" > "$work/$lib.jsonl"
done
printf 'Per-case logs in %s\n' "$work"
```

The comparison uses the ordinary checked back end at stage S0. It
establishes agreement on the recorded executions only.

## Apple ARM64 qualification

The frozen build used Rust 1.94.1. The compiler source fingerprint was
`a2dbefbba82f868ad5b870cb5f1065961d02db9309af39d6873a76c92a9d532e`.
The executable's own SHA-256 was
`a2b1a5f52095987a7cd8f4d83dce19043935ff35e9a21833552f280d31372b3f`.

| Library | Interpreter | Checked native | ASan | TSan | Verified obligations | Reproduced files |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Serde JSON | 126 | 126 | 126 | 126 | 2,363 | 2,366 |
| Tokio | 196 | 196 | 196 | 196 | 1,677 | 1,680 |
| Actix Web | 499 | 499 | 499 | 499 | 6,004 | 6,007 |

All 196 Tokio and 499 Actix Web interpreter case records matched the
original executable by kind and name, including the records for previously
skipped examples. All 821 library cases matched in checked native, ASan
and TSan modes with zero skips. Actix Web includes Tokio, so 291 newly
observed entries represent 177 distinct examples across these two linked
packages.

The 695 linked networking cases also matched the previous full run in
each of the four modes. That run used Rust 1.97.1 with compiler source
fingerprint
`11370498dd0eb93d4fbb4009adaa94dcde0ffed790468772fecccbcc596c44ac`
and executable SHA-256
`c6854fd4527d0a7f690e58818a95a8a79efa1bcc0a5b30c19b30b20510d963cb`.

The [macOS package job](../.github/workflows/kamotsu-package-tests.yml)
always runs the native harness unit tests. It requests the checked
framework run when `kamotsu plan --resolve-tools` resolves the Apple
ARM64 recipe and the Tokio application's OpenSSL provider. A missing
tool is reported as a skipped qualification in the job summary. The
instrumented runs above were separate local checks.

## Native application checks

Run these probes with the same frozen compiler. The HTTP driver needs
loopback sockets and `curl`.

```sh
python3 -B scripts/check-services-frameworks.py --conformance
```

On Apple ARM64, all three applications replayed every obligation under
`makoto-linear/4` with zero cache hits and zero rejected candidates. Each
application includes its dependencies. Keep these totals separate from
the library release counts.

| Application | Replays | Checked execution |
| --- | ---: | --- |
| Serde JSON vectors | 2,512 | 7,575 records agreed across 1,259 documents and the additional exact-object and Rust fixtures |
| Tokio sync | 1,849 | 10,000 joined tasks, 32,000 ordered channel messages, 1,000 one-shot deliveries and zero failed checks |
| Actix Web demo | 6,080 | 90 of 90 checks passed, including graceful shutdown |

The [comparison of the generic and typed Rust writers](services-niue-receipts.md)
uses a separate reference. The generic writer still disagrees on 146
documents.
