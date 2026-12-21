# Read a Makoto error with Pip

Try either command in a Makoto package.

```sh
kamotsu check --classroom
kamotsu test --classroom
```

You can also run `makotoc --classroom check`. Look for the line marked
with a caret. What was the program trying to do there?

Suppose you have a row of treats and ask for the one at position 3.
One of Pip's clues looks like this.

```text
=^.^=  Start counting slots at zero. Where will Pip land?
      [ A ][ B ][ C ]
        0    1    2      Slot 3 is past the end.
     Check that the index is smaller than the length before reading a slot.
```

Point to the first treat. Its position is 0. Now point to C. What position
will you give Pip?

## For teachers

`--classroom` adds short notes to common syntax, name, type, ownership
and proof diagnostics. The original code, message and location stay visible.
With `--message-format json`, look in the diagnostic's `notes` array.
The flag changes only the explanation. It does not affect the generated
program, proof obligations, exit code, lock selection or release policy.

### When a test needs an exact answer

An `assert` needs a proof even inside a test. Consider a tiny example.

```text
fn count() -> u8 { 7 }

#[test]
fn seven_treats() {
    let treats = count();
    assert treats == 7;
}
```

The type `u8` promises a number between 0 and 255. By itself that promise
does not establish 7. If every caller needs that guarantee, put
`ensures result == 7` on `count`.

For a particular test, Makoto 0.2 also offers
[closed test assertions](../kotowari/04-verification.md#10-closed-test-assertions-under-rules-3-02-opt-in).
When the default `makoto-linear/4` profile leaves an eligible assertion open,
Kamotsu points out this option even without `--classroom`. It checks eligibility
against the linked program, including calls in branches the test never visits.
An ordinary helper's assertions keep their own proof obligations.

To try it in an unlocked copy of the package, set the following value
in the existing `[toolchain]` table and run `kamotsu test`.

```toml
proof_profile = "makoto-linear/5"
```

Profile 5 can additionally check a deterministic, effect-free test by
replaying it from the beginning. All the assertions it reaches must hold.
This route also trusts the Core interpreter and specification evaluator.
It cannot establish a contract for arbitrary inputs. See
[eligibility and limits](../kotowari/A3-native-linear.md#6-closed-test-assertions).

A recognized older `Kamotsu.lock` can keep the original profile active.
When changing profiles, review the result of a full `kamotsu prove` in the
unlocked copy before adopting the new lock. A partial `prove --item` cannot
make that change.
