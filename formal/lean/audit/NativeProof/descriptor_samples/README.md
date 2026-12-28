# Replay descriptor observations

The [route predictor](src/route.mkt) uses the original row, owner
history and either independent search selections or the logged results.
It tracks the allocator tick and preceding markers separately. Site 2
records the zero initializer even when the command has no value.

The [decoder](src/verify.mkt) reconstructs each 192-bit vector from
allocations live at the sample. It checks the address of every copy
against the inline table, live buffers and simultaneously live stack
objects. It compares the hash query and the local side of each transfer
with separately captured addresses and words. The checks cover 548
samples at 41 sites and 693 descriptor values per layout.

The [controls](src/edits.mkt) require 24 changed logs to fail at the
specified call. Five [transient assignment changes and two redirects
of destructor arguments](src/variants.mkt) execute in fresh C runs.
Each of the seven changed runs must fail before repair. The repaired
sample must pass using that run's own addresses. The host passes both
versions on to the [independent Lean replay](../capture_proofs/README.md).

From `formal/lean`, use a Kamotsu built from this checkout and the
[exported table history](../payload_trace/README.md).

```sh
a=audit/NativeProof
bash "$a/descriptor_samples/test.sh" history
python3 -B "$a/arena_capture.py" --headers --history history --readback
python3 -B "$a/arena_capture.py" --headers --history history --readback --sanitize
```

The first command checks the portable route bytes and malformed source
inputs. The two live commands check all three layouts and collect the
changes. Run the Lean audit separately to check its proof terms.
