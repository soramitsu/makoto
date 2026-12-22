# Minimize a cost beyond 128 bits

Run these commands from the repository root. Both searches measure the
[original Makoto functions](src/cost.mkt) directly. They need neither
training data nor a replacement function.

```sh
kamotsu --package examples/learn-bigint learn --item cost::distance \
    --minimize --probes 32 --at-most 0

kamotsu --package examples/learn-bigint learn --item cost::loss \
    --minimize --probes 32 --at-most 340282366920938463463374607431768211463
```

Let `CENTER = 2^200 + 17` and `FLOOR = 2^128 + 7`. The unsigned
`distance(x)` measures the distance to `CENTER`. The signed `loss(x)`
adds `FLOOR` to the distance to `-CENTER`. In these examples the formulas
give us the exact minima, so we can check the reported measurements.

| Function | Best input | Measured output | Calls |
| --- | --- | --- | --- |
| `cost::distance` | `CENTER` | `0` | 3 |
| `cost::loss` | `-CENTER` | `FLOOR` | 6 |

## Adapt the search

Use `BigInt` for a signed value and `BigUint` for a nonnegative one in
a Makoto 0.2 package. The [specification](src/cost.spec.mkt) shows how
to state the two branches separately, including the condition that keeps
each unsigned subtraction in range. Check the examples in native code
with `kamotsu --package examples/learn-bigint test --native`.

Without `--bounds`, the search can expand in both directions for `BigInt`
and upwards from zero for `BigUint`. To restrict one side, add
`--bounds '[["340282366920938463463374607431768211456",null]]'`
to the first command. Quote large integers in JSON bounds and in rows
supplied with `--inputs`. Use a plain decimal argument for `--at-most`.

If you don't know the minimum, omit `--at-most`. The search reports the
lowest output it actually measured. A finite probe budget can miss a
better input, and a signed cost can decrease without a minimum. See the
[search guide](../../docs/learn-minimize.md#arbitrary-precision-inputs-and-costs)
for the strategy and its limits.
