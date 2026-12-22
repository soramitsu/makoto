# Prove that an indexed lookup improves retrieval

The [original lookup](src/lookup.mkt) knows that key zero is missing.
It times out on every other key. The indexed lookup knows the same
missing key and finds every existing file. In this example the expected
file identifier is the key itself.

| Original | Candidate | Accepted by `lookup::at_least_as_good` |
| --- | --- | --- |
| Timeout | Timeout | Yes |
| Timeout | Correct file | Yes |
| Correct file | Timeout | No |
| Correct file | Correct file | Yes |
| Any outcome | Wrong file | No |

A missing-file answer is valid only for key zero. The predicate receives
the shared request and both results. A new success must pass the same
validity check even when the original provided no file to compare with.

The following commands use the v2 policy digest for this specific example.
Review the lookup and its predicate before adopting this value as a trusted
pin. Run the commands from the Makoto repository root.

```sh
out=$(mktemp -d)
strict=c4295e90fc4d784b48d2dbb466725099ab528800a8774f0e89feeb6f05ef57a7
kamotsu --package examples/learn-refinement learn --compare \
    --item lookup::original --as lookup::indexed \
    --prove-refinement strict --predicate lookup::at_least_as_good \
    --expect-policy "$strict" --out "$out/strict"
kamotsu --package "$out/strict" learn --check-refinement --expect-policy "$strict"
```

Bare replay checks the policy in the saved proof. To require the same
predicate in a future proof, keep the reviewed `refinement.policy_digest`
from `learn.json` outside the package and pass `--expect-policy HEX` on
generation or replay. See [policy pinning](../../docs/learn.md#pin-the-policy-and-replay-the-proof).

The proof covers all 256 keys. The witness in `learn.json` sets bit
zero of input zero, giving key `1`. The original returns `Timeout`
and the index returns `Found(1)`. Reversing the two function names
fails because the original drops an existing success.

Adding a branch objective changes the policy digest. To require both
better retrieval and no extra branches, use the Pareto policy below.

```sh
pareto=f5dcfa2043e4d041f56e3e1260613206feb9845c83951b35c3e871b49b6d23d1
kamotsu --package examples/learn-refinement learn --compare \
    --item lookup::original --as lookup::indexed \
    --prove-refinement pareto --predicate lookup::at_least_as_good \
    --metric branches --expect-policy "$pareto" --out "$out/pareto"
kamotsu --package "$out/pareto" learn --check-refinement --expect-policy "$pareto"
```

`Timeout` is an explicit outcome of this model. The example performs no
network I/O. See [refinement proofs](../../docs/learn.md#prove-a-refinement)
for the separate Core step deadline and all five comparison modes.
