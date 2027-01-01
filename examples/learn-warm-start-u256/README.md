# Learn a U256 starting point

Makoto 0.2 provides `U256` through `use std::uint;`. The [search](src/x.mkt)
uses `while uint::lt(target, candidate)` and returns a candidate at or
below the target. The [specification](src/x.spec.mkt) compares the high
words first and the low words only when the high words match.

Run these commands from the repository root. The first two build
Kamotsu from its Makoto source with a C11 compiler. Skip them if
`target/makoto` has it already. The learner proves each proposal together
with the linked standard library.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
k=target/makoto/bin/kamotsu
out="$(mktemp -d)/learned"
"$k" --package examples/learn-warm-start-u256 learn --item x::y \
  --warm-start --samples 64 --max-error 0 --out "$out"
"$k" --package "$out" test
cat "$out/src/x.mkt"
```

To choose the training calls yourself, replace `--samples 64` with
`--inputs calls.json`. Supply a decimal string for each whole argument.
For example, this file contains two calls around 2^200.

```json
[["1606938044258990275541962092341162602522202993782792835302376",
  "1606938044258990275541962092341162602522202993782792835301376"],
 ["1606938044258990275541962092341162602522202993782792835302387",
  "1606938044258990275541962092341162602522202993782792835301379"]]
```

Use a larger representative set for meaningful timing. The learner
treats each `U256` as one unsigned value from 0 through 2^256 − 1.
`learn.json` preserves each measured argument and result as a decimal
string. Add `--selection static` to compare interpreter steps.
