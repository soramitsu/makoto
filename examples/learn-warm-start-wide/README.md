# Learn a wide integer seed

Each [search](src/wide.mkt) starts at `input` and moves down until
`candidate <= target`. A large gap takes one jump followed by at most
128 smaller updates. This keeps automatic training practical for values
hundreds of bits long. The [contract](src/wide.spec.mkt) accepts any
candidate at or below both arguments.

Run from the repository root.

Use the [installed Kamotsu](../../README.md#build-from-source) or put the `bin`
directory of a [local build](../../docs/learn.md#try-an-example) first on `PATH`.

```sh
out="$(mktemp -d)/learned"
kamotsu --package examples/learn-warm-start-wide learn --warm-start \
  --item wide::trim_signed --samples 32 --max-error 0 --out "$out"
kamotsu --package "$out" test
cat "$out/src/wide.mkt"
```

Choose a fresh output directory for each run.

| Function | Argument and return type |
| --- | --- |
| `wide::trim64` | `u64` |
| `wide::trim128` | `u128` |
| `wide::trim_signed` | `BigInt` |
| `wide::trim_unsigned` | `BigUint` |

The command generates 32 calls, fits on 25 and compares the complete
searches on the remaining seven. The optional `--max-error 0` requires
the private seed to predict every training answer exactly. Omit it to
allow approximate starting points. Either way, the generated function
keeps the loop and must prove the original postconditions.

For a two-word unsigned integer, see the [U256 example](../learn-warm-start-u256/README.md).
