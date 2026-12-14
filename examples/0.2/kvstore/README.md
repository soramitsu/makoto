# A key-value store with undo

The [demo](src/main.mkt) sets `colour` to `red`, replaces it with `green`,
deletes it and undoes the deletion. From the repository root, run

```sh
cargo build --locked --release -p kamotsu
target/release/kamotsu --package examples/0.2/kvstore run
```

On a successful run the program prints

```text
green
-
green
```

The dash means the key was absent. Undo restores the value immediately
before the deletion, so the last line is `green`. The demo checks every
byte of both reads, the intervening miss and the results of delete and
undo. It stops with status 1 at the first error or unexpected result.

To reproduce a failed read just after deletion, run

```sh
target/release/kamotsu --package examples/0.2/kvstore run --alloc-fail-at 21
```

This prints `green` and then `out of memory`. The demo exits with status 1
before undo. Even a missing key needs storage for the lookup key.

## Read the contract

In [the specification](src/kvstore.spec.mkt), `view(s)` is a mathematical
map from keys to bytes. The store keeps a linked history. Each node
remembers the key and either its previous value or the fact that it was
absent. Applying all those changes in reverse gives `origin(s)`.
The depth decreases at each link, which makes that definition finite.

| Operation | On success |
| --- | --- |
| `get` | Returns a copy of the bytes or `None` for a missing key. |
| `put` | Updates the map and records one step. |
| `delete` | Records one step and returns whether the key existed. Even `Ok(false)` records a step. |
| `undo` | Restores the saved entry or its absence and pops one step. Returns `Ok(false)` for empty history. |

The [allocation guarantee](../../../kotowari/01-language.md#errors-conditional-on-allocation-failure-02)
on `get` rules out an implementation that always returns `Err`. The
implementation reserves space for the key first. A miss returns
`Ok(None)` without copying a value. A hit needs a second reservation
for the returned bytes. If either reservation fails, the call returns
`Err(AllocError)`.

All three operations that change the store preserve its origin. If one
returns an allocation error, both the map contents and the history stay
unchanged. The [implementation](src/kvstore.mkt) and
[proofs](src/kvstore.proof.mkt) show where each guarantee is established.
The [table examples](../../../std/collections/src/collections.spec.mkt)
use `A` and `E`, which share a bucket, to check that lookup compares the
full key and replacement returns the previous bytes.

### Why the history matters

Imagine undoing the change from `red` to `green`. A successful undo must
restore `red` and leave the first insertion on the stack. The next undo
should remove the key. If allocating a copy of `red` fails, the store
must still hold `green` and the next undo must retry the same change.

Checking the colour after one call misses a bug that clears the entire
stack. The [regression test](../../../crates/kamotsu/tests/services_acceptance.rs)
introduces that bug separately on the success and error paths. Run it with

```sh
cargo test --locked -p kamotsu --test services_acceptance kvstore_undo_distinguishes
```

## Check the failure paths

Run the tests, then repeat them with the first allocation forced to fail.
The counter starts at one and resets for each test and example.

```sh
target/release/kamotsu --package examples/0.2/kvstore test
target/release/kamotsu --package examples/0.2/kvstore test --alloc-fail-at 1
cargo test --release --locked -p kamotsu --test services_acceptance -- --ignored --exact kvstore_survives_every_allocation_failure
```

In the first run, look for `result differs` under `kvstore::@example12`.
This [example](src/kvstore.spec.mkt#L189) checks that the contract allows
`push_byte` to return `Err(AllocError)` and leave `[1]` unchanged. With
memory available, the call succeeds and the vector becomes `[1, 2]`.
With `--alloc-fail-at 1`, the same example reports `observed the same
outcome`. Both runs should pass.

The last command tests each allocation in the test and example suite.
The demo has a separate execution path. Run its regression to check
the status, the exact output and where execution stops at each of its
28 allocation attempts. On Unix the same filter also tests checked and
release C with a test allocator.

```sh
cargo test --locked -p kamotsu --test services_acceptance kvstore_demo_
```

The [release rehearsal](../../../docs/native-proof-tasks.md#lookup-and-undo-in-the-linked-store)
also checks the source proofs, native execution and independent verification.
