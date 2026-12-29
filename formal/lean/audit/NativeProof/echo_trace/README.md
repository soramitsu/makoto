# Echo socket audits

Build `audit.NativeProof.EchoHost`, then run these commands from
`formal/lean`.

```sh
lake env bash audit/NativeProof/echo_host.sh
"$MAKOTOC" emit-c --release "$WORK/echo" > "$WORK/echo.c"
lake env bash audit/NativeProof/echo_calls.sh --package "$WORK/echo" \
  --verifier "$KAMOTSU" --ofuda "$WORK/echo/target/release/echo.ofuda" \
  --generated-c "$WORK/echo.c" --policy "$POLICY" --reviews "$REVIEWS"
```

The first command uses native loopback TCP to exercise sentinels, short
writes and nonzero offsets. The peer signals EOF while keeping the read
side open. The second audit requires an Apple ARM64 release with matching
generated C, verifier, runtime sources and a confirmed detached review.
It compares the peer-visible bytes of the original and instrumented
executables on two overlapping connections. Only the generated C in the
second executable sees the four observation wrappers.

`echo_loop` performs network I/O in a checked native executable.
`echo_trace` checks identities and handle lifetimes and generates the Lean
modules. The Lean tests prove the observed outputs and reject nine altered
claims per connection. The scripts accept `--lean-path DIR` and
`--lean-bin DIR` for an isolated build. Set `KAMOTSU` for temporary
reader builds or supply `ECHO_LOOP` and `ECHO_TRACE` as frozen binaries.

The fast reader fixture in `bash audit/NativeProof/echo_trace/test.sh`
checks the generated proof hash and altered logs without opening sockets.

## Delivery schedules and the bounded Core interpreter

Build the Rust observer with `cargo build --locked --offline -p kamotsu --example echo_core`
from the repository root. Set `OBSERVER` to the resulting absolute path under
`target/debug/examples` and `KAMOTSU` to a compiler from this checkout.
With an independently verified Echo release, build `audit.NativeProof.EchoDelivery`
and `audit.NativeProof.EchoHost` and run the following from `formal/lean`.

```sh
release=$WORK/echo/target/release
lake env bash audit/NativeProof/echo_delivery.sh --package "$WORK/echo" \
  --observer "$OBSERVER" --ofuda "$release/echo.ofuda" --lean
lake env bash audit/NativeProof/echo_core.sh --package "$WORK/echo" \
  --observer "$OBSERVER" --ofuda "$release/echo.ofuda" --executable "$release/echo"
```

Both commands build the native [echo_audit](../echo_audit/src/main.mkt)
package in a disposable directory. Set `ECHO_AUDIT` to use a frozen executable.
The observer loads validated Core without invoking the proof producer. The
audits compare the canonical Core digest against the supplied Ofuda. They
assume the release has already passed independent verification.

The [instruction check](../echo_audit/src/shape.mkt) matches the send loop
and its progress record. A separate interpreter executes 1,021 scripted
schedules and six handler cases, including partial sends, a stalled write,
errors and a full 4,096-byte buffer. It checks that substituting a zero for
the host call still updates the public counters but omits the actual send.
With `--lean`, Lean checks all 29 schedules up to three bytes. Omit that flag
for the service release checks, which require no Lean installation.

The Core audit interprets one already accepted connection at a time with
private counters and an uncontended statistics callback. Only reached
operations of the Echo handler and its callees are supported. It checks
completion, two TCP traces and 18 altered claims. Supplying both
`--executable` and `--ofuda` also checks the executable digest and compares
the peer bytes through EOF. This comparison allows different write
boundaries. It makes no claim about the scheduler or all compiled runs.
Omit both flags to check the observed Core alone.

