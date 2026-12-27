# Linked call ranks

Run `formal/native/release/call_rank/test.sh` for a two-function fixture,
including a recursive call and changed text boundaries. Supply the
optimized Norito library as a positional argument to check the original
definitions and all 100 Saniwa batches. That archive has image SHA-256
`7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d`.

The host [call_graph.py](../call_graph.py) binds the original bytes,
function ranges, verified libSystem slots and stack depths from Flow.
The Makoto checker reads the complete text, derives inter-function
branches, rejects cycles, assigns each routine a rank and packs groups of
up to 16 little-endian instructions. The balanced lookup expressions and
eight-chunk batches preserve the verifier's original base. The reader
accepts up to 64 MiB of input, 4,096 routines and 4,096 linkage records
with text addresses below 4 GiB.

```sh
python3 -I formal/native/release/call_graph.py --emit library.dylib
python3 -I formal/native/release/call_graph.py --branches library.dylib
python3 -I formal/native/release/call_graph.py --mutations library.dylib
```

The first command produces the input for the Rust Saniwa driver. The two
standalone controls run Lean and leanchecker on the branch correspondence
and seven word or slot changes. Full evidence production and replay also
run both controls. See the reproduction commands in the host module.
