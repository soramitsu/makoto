# Learn a wide integer seed

Each [search](src/wide.mkt) starts at `input` and moves down until
`candidate <= target`. A large gap takes one jump followed by at most
128 smaller updates. This keeps automatic training practical for values
hundreds of bits long. The [contract](src/wide.spec.mkt) accepts any
candidate at or below both arguments.

Run these commands from the repository root. The first two build
Kamotsu from its Makoto source with a C11 compiler. Skip them if
`target/makoto` has it already.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
k=target/makoto/bin/kamotsu
out="$(mktemp -d)/learned"
"$k" --package examples/learn-warm-start-wide learn --warm-start \
  --item wide::trim_signed --samples 32 --max-error 0 --out "$out"
"$k" --package "$out" test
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
