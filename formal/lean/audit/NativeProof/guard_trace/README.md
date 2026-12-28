# Guard observations

The [installer](src/install.mkt) reads the [11 sites](sites.tsv), matches
each condition in its own C function and checks that removing the probes
restores the original bytes. The [reader](src/log.mkt) records both the
allocator tick and the count of preceding non-guard events, including
zero-byte transfers. It preserves the order of all 548 descriptor samples
and 262 guard decisions across 35 calls.

The [path check](src/check.mkt) predicts the positions and truth values
from the original commands, owner history, search results and independently
decoded header writes. The [20 log controls](src/main.mkt) include
exchanging two equal decisions at the same tick and moving the result
test past the guarded read. Each edit must fail for its expected reason.

From `formal/lean`, with a Kamotsu built from this checkout and an
[exported history](../payload_trace/README.md), run

```sh
a=audit/NativeProof
bash "$a/guard_trace/test.sh"
python3 -B "$a/local_guard_capture.py" --history history
python3 -B "$a/local_guard_capture.py" --history history --sanitize
bash "$a/local_controls.sh" --branches --history history --observe
```

The live adapter compiles and observes the three memory layouts and
passes the original bytes to Makoto. The final command also compares
the independent [projected C paths](../descriptor_paths/README.md)
with the observed order and runs the real inverted guard.
