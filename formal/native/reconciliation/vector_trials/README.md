# Grouped batch reference

The [scalar model](src/ledger.mkt) works on the eight physical row
fields. It checks conservation with a full sum, tests row shape, checks
the two counters before any amount, and computes all new values before
publishing a successful row. It uses unsigned 128-bit amounts with
overflow checks. It shares no equations with the solver or the checked
implementation.

Run `sh formal/native/reconciliation/vector_trials/test.sh` from the
repository root with a current Kamotsu. The stream digests cover the
complete inputs and answers from the previous independent Python
implementation. `hardware.json` records the symbolic and SLEIGH
observations for the request stream. To run those checks against the
live tools, use the [grouped reproduction](../grouped-arm64.md#reproduction).

## Commands and wire format

All integers use little-endian byte order. Each packed row contains a
one-byte kind, six u64 fields and a one-byte flags value. An opening
ledger has seven u128 fields. In a published ledger the two counts are
u64 values, and each wide amount is a pair of u64 words, high first.

* `reference FILE` accepts an opening ledger, eight u64 lengths and
  up to 65,536 packed rows. An oversized batch or any mismatched
  length produces status 7. The reply is a u32 accepted prefix length,
  a u32 status and 96 bytes containing the published ledger.
* `corpus`, `sail` and `extended` emit 246, 12 and 253 cases in the
  original order. Each case begins with a newline-terminated ASCII
  label, a u32 row count and a u32 mismatched column index (8 if all
  lengths match). The opening, packed rows and reference reply follow.
  The native generator checks each reply against the accepted prefix.
* `retail` generates the eight million-row columns from the xorshift64*
  seed, then 17 published ledgers. The first ledger is empty and each
  subsequent ledger includes the next slice of up to 65,535 rows.
* `requests` emits the 12 architecture queries. `check FILE` compares
  the corresponding observations with the expected answers. The
  instruction models, emulator and solver remain external.
