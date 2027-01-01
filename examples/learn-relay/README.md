# A four-hop relay

[`relay::signal`](src/relay.mkt) runs four synchronous rounds. Each vertex
receives the sum of its incoming neighbors' previous readings, capped at
255. Parallel edges contribute separately and cycles can carry a reading
back to its starting point.

The first two [training graphs](graphs.json) share the same directed chain
`0 → 1 → 2 → 3 → 4`. The root is vertex 4. Only vertex 0 changes, from 7
to 103. Three rounds cannot distinguish the graphs at the root. The fourth
round delivers the two distinct answers.

## Reproduce the fit and benchmark

Run from the repository root with Clang and `jq`.
Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
k=$(command -v kamotsu)
out="$(mktemp -d)"
examples/learn-relay/benchmark.sh --kamotsu "$k" --report "$out/relay.json"

"$k" --package examples/learn-relay learn \
  --item relay::signal --as relay::preview --architecture gnn --hops 4 \
  --inputs examples/learn-relay/graphs.json --max-error 0 --selection native \
  --out "$out/fit"
cat "$out/fit/src/relay.mkt"
```

The [driver](benchmark.sh) checks that the three-hop search fails, verifies
the four-hop fit on all 12 graphs and recomputes selection from the raw
native timing pairs. It also checks the actual preview answers on an unseen
reversed chain, a cycle and two parallel self-loop cases in the
[specification](src/relay.spec.mkt).

Timing uses the small training graphs. The teacher initializes 4,096-entry
arrays every round. The learned code uses smaller buffers for up to 64
vertices and computes the final round only at the root. See the
[two-hop benchmark](../learn-graph/README.md) for a comparison across
different graph sizes and root degrees.
