# Closed fixture progress

The [generator](src/main.mkt) receives raw machine bodies, frame observations
and routes from the independent instruction observer. The [input checks](src/context.mkt)
bind the loan, callee and guard reports to one image and to the actual Lean
source of each proof. The [linked reader](src/linked.mkt) resolves the
Core ranges, projects the import and entry columns, reads the Text call
instruction, and records the compiled module digest. It preserves the
full 128-bit bound. The [driver](check.sh) runs Lean and leanchecker on
every resulting module. The [closed interpreter](../../package_closed.py)
supplies the register, private stack and path observations.

## Literal fixtures

The [stack reader](src/stack.mkt) reconstructs each reached call from private
stack cells, registers and local descriptors. The [site generator](src/site.mkt)
specializes the parser, CRC and formatting helper claims at those calls.
The Lean proof walks the machine code and compares the full sequence of
call sites with the reconstructed claims. It also checks the altered call
instruction in each module.

Run the synthetic tests from the repository root with a Kamotsu built from
this checkout. An optional argument selects a prebuilt `fixture_progress`
binary. The tests check generation and rejection without Lean.

```sh
sh formal/native/release/fixture_progress/test.sh
```

For full replay, use one closed-call qualification and its matching proof
directories. Pass the UTF-8 vector and scalar directories separately when
they are outside the UTF-8 directory.

```sh
sh formal/native/release/literal_fixture_progress.sh "$image" "$core" "$work/literal" \
    "$domains" "$guards" "$parse" "$formatter" "$crc" "$control" "$utf8" \
    --vector "$vector" --scalar "$scalar"
```

## Text fixture

The [graph traversal](src/walk.mkt) summarizes the proved initialization
loop and the canary branch. It rejects a reachable cycle, an entry into
the middle of the initializer, an unproved exit or a missing call. It
uses `std::graph::weighted_costs` with 128-bit instruction counts and
emits one theorem per reached node in dependency order. The synthetic
test above includes two calls whose individual bounds exceed 64 bits.

Run the [loan proof](../text_loans/README.md) before composition. Use its
output at `$guards/text/domains` from the same guard qualification.

```sh
sh formal/native/release/text_fixture_progress.sh "$image" "$core" "$work/text" \
    "$empty" "$bulk" "$utf8" "$control" "$guards" --vector "$vector" --scalar "$scalar"
```

For the linked image beginning `2b1150f4`, the two validator calls and
two writer calls yield a bound of 1,365,059,061,454,506,828,216
instructions. This bound includes the writer's worst-case cost twice.
The ordinary source proof and the machine assumptions in the emitted
report remain separate requirements.
